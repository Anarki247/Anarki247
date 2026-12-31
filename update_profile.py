"""Daily public profile. Runs with Python 3.10+ and the standard library."""
import json
import unicodedata
from html import escape
import xml.etree.ElementTree as ET
import os
import re
import sys
import time
from datetime import datetime, timedelta, timezone
from pathlib import Path
from random import Random
from urllib.error import HTTPError, URLError
from urllib.parse import urlencode
from urllib.request import HTTPRedirectHandler, Request, build_opener

USER = "Anarki247"
BEGIN, END = "<!-- profile:daily:start -->", "<!-- profile:daily:end -->"
OLD = ("[![Anurag's GitHub stats](https://github-stats-extended.vercel.app/api?"
       "username=Anarki247)](https://github.com/stats-organization/github-stats-extended)")
OUT = Path("profile")
WORKSHOP = "https://steamcommunity.com/profiles/{}/myworkshopfiles/"
ITEM = "https://steamcommunity.com/sharedfiles/filedetails/?id="
STEAM = "https://api.steampowered.com"


class Problem(Exception):
    """A safe, non-secret error for the Actions log."""


class NoRedirect(HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        # Never forward the GitHub or Steam credentials to another origin.
        return None


def fetch(url, label, *, headers):
    opts = {"User-Agent": USER + "-profile/1.0", **headers}
    request = Request(url, headers=opts)
    client = build_opener(NoRedirect)
    for attempt in range(3):
        try:
            with client.open(request, timeout=20) as response:
                body = response.read().decode("utf-8")
            return json.loads(body)
        except HTTPError as exc:
            error = f"{label} HTTP {exc.code}"
            if exc.code < 500 and exc.code not in (408, 429):
                break
        except (URLError, OSError, ValueError):
            error = f"{label} 暂时无法访问或返回了无效内容"
        if attempt < 2:
            time.sleep(2 ** (attempt + 1))
    raise Problem(error)


def number(n):
    if type(n) is int and n >= 0:
        return n
    raise Problem("统计字段为空或格式有误")


def _patch(files):
    # Require a complete, single page of text changes. Never equate two missing
    # patches (binary files, large diffs) or match a subset of a larger commit.
    if not isinstance(files, list) or not 0 < len(files) < 100:
        return None
    changes = {}
    for file in files:
        name, patch = file["filename"], file.get("patch")
        if (not name or name in changes or not patch or not patch.startswith("@@ ")
                or not re.fullmatch("[0-9a-f]{40}", file["sha"])
                or file["status"] not in ("added", "removed", "modified", "renamed")
                or (file["status"] == "renamed" and not file.get("previous_filename"))):
            return None
        lines = patch.split("\n")
        added = sum(line.startswith("+") for line in lines)
        removed = sum(line.startswith("-") for line in lines)
        if added + removed == 0 or (added, removed) != (file["additions"], file["deletions"]):
            return None
        changes[name] = (file.get("previous_filename"), file["status"], file["sha"], patch)
    return changes


class _Adoptions:
    """Optional evidence only. Keep the GitHub state even on a verified match."""

    def __init__(self, get, profile):
        self.get = get
        self.login = profile["login"]
        self.user_id = profile.get("id")
        self.remaining = 24
        self.commits = {}
        self.patches = {}
        self.listed = {}
        self.used = set()

    def _read(self, path, **params):
        if not self.remaining:
            raise Problem("Adoption lookup budget exhausted.")
        self.remaining -= 1
        return self.get(path, per_page=100, **params)

    def _author(self, record):
        author = record.get("author") or {}
        return (author.get("id") == self.user_id
                and author.get("login", "").casefold() == self.login.casefold())

    def _listed(self, repo):
        # Only spend requests on the contributor list after a full patch match.
        if repo not in self.listed:
            for page in range(1, 6):
                rows = self._read(f"repos/{repo}/contributors", page=page)
                if not isinstance(rows, list):
                    return False
                if any(row.get("id") == self.user_id and row.get("contributions", 0) > 0
                       for row in rows):
                    self.listed[repo] = True
                    return True
                if len(rows) < 100:
                    break
            self.listed[repo] = False
        return self.listed[repo]

    def _candidates(self, repo, pull):
        # Try the original SHA first, then the commits nearest to closure. Avoid
        # spending the entire request budget on one busy upstream.
        closed = datetime.fromisoformat(pull["closed_at"].replace("Z", "+00:00"))
        ranked = []
        for row in self.commits[repo]:
            original = row["sha"] == pull["head"]["sha"]
            date = row["commit"]["committer"]["date"]
            if original or date >= pull["created_at"]:
                when = datetime.fromisoformat(date.replace("Z", "+00:00"))
                ranked.append((not original, abs(when - closed), row["sha"]))
        return [sha for _, _, sha in sorted(ranked)[:5]]

    def check(self, entry, pull=None, files=None):
        if entry["state"] != "closed" or not self.user_id or not self.remaining:
            return
        repo = entry["repo"]
        path = f"repos/{repo}/pulls/{entry['number']}"
        upstream = f"repos/{repo}/commits"
        try:
            # No sha parameter: GitHub lists commits reachable from the default
            # branch. Looking up a PR head by SHA alone would include fork commits.
            if repo not in self.commits:
                rows = self._read(upstream, author=self.login)
                self.commits[repo] = [c for c in rows if self._author(c)
                                      and len(c["parents"]) == 1
                                      and re.fullmatch("[0-9a-f]{40}", c["sha"])]
            if not self.commits[repo]:
                return
            if pull is None:
                pull = self._read(path)
            if (pull["state"] != "closed" or pull["merged_at"] is not None
                    or pull["user"]["id"] != self.user_id or pull["number"] != entry["number"]
                    or pull["base"]["repo"]["full_name"].casefold() != repo.casefold()
                    or pull["base"]["ref"] != pull["base"]["repo"]["default_branch"]
                    or not 0 < pull["changed_files"] < 100):
                return
            if files is None:
                files = self._read(path + "/files")
            expected = _patch(files)
            if not expected or len(expected) != pull["changed_files"]:
                return
            for sha in self._candidates(repo, pull):
                key = (repo, sha)
                if key in self.used:
                    continue
                if key not in self.patches:
                    commit = self._read(upstream + "/" + sha)
                    if commit["sha"] != sha or not self._author(commit):
                        continue
                    self.patches[key] = _patch(commit["files"])
                if self.patches[key] == expected:
                    # A resubmission merged under the same author's account
                    # already counts as a merged PR, not a second adoption.
                    related = self._read(upstream + "/" + sha + "/pulls")
                    if (not isinstance(related, list) or len(related) >= 100
                            or any(pr["merged_at"] and pr["user"]["id"] == self.user_id
                                   for pr in related)):
                        continue
                    if not self._listed(repo):
                        return
                    entry["adopted_sha"] = sha
                    self.used.add(key)
                    return
        except Problem as exc:
            if str(exc).endswith((" HTTP 403", " HTTP 429")):
                self.remaining = 0
        except (KeyError, TypeError, AttributeError, ValueError):
            return


def github():
    """Collect public activity without using private repositories or account scopes."""
    import os
    import re
    from collections import Counter
    from datetime import date, timedelta, datetime
    from urllib.parse import urlencode

    user = USER.casefold()
    token = os.getenv("GH_TOKEN", "").strip()
    public_headers = {"Accept": "application/vnd.github+json"}

    def api(path, **args):
        # Only construct API URLs here. Never forward credentials to URLs from responses.
        url = "https://api.github.com/" + path
        if args:
            url += "?" + urlencode(args)
        if token:
            try:
                return fetch(url, "GitHub " + path,
                             headers={**public_headers, "Authorization": "Bearer " + token})
            except Problem as exc:
                # An installation token may not have access to public resources outside
                # its repository. All endpoints used here also allow anonymous reads.
                if not str(exc).endswith((" HTTP 401", " HTTP 403", " HTTP 404", " HTTP 422")):
                    raise
        return fetch(url, "GitHub " + path, headers=public_headers)

    def require(ok):
        if not ok:
            raise Problem("GitHub 公开数据缺失、重复或在分页时发生变化，请稍后重试")

    def public_name(repo):
        name = repo["full_name"]
        require(repo["private"] is False and repo.get("visibility", "public") == "public"
                and re.fullmatch(r"[A-Za-z0-9-]+/[A-Za-z0-9_.-]+", name)
                and name.split("/")[1] not in (".", ".."))
        return name

    def pages(path, expected=None, **args):
        count = 0
        for page in range(1, 1001):
            batch = api(path, page=page, per_page=100, **args)
            require(isinstance(batch, list) and len(batch) <= 100)
            yield from batch
            count += len(batch)
            if len(batch) < 100 or count == expected:
                require(expected is None or count == expected)
                return
        raise Problem("GitHub 列表过长，未生成不完整的统计")

    def search(kind, query, *, count_only=False, start=None, end=None):
        # The search API only exposes the first 1,000 matches. Split large result
        # sets into disjoint date ranges and verify the complete count each time.
        commits = kind == "commits"
        field = "committer-date" if commits else "created"
        terms = query if start is None else f"{query} {field}:{start}..{end}"
        opts = dict(q=terms, per_page=1 if count_only else 100,
                    sort=field, order="desc")

        def get(page):
            batch = api("search/" + kind, page=page, **opts)
            require(batch["incomplete_results"] is False and isinstance(batch["items"], list))
            return number(batch["total_count"]), batch["items"]

        total, rows = get(1)
        if count_only:
            return total
        if total > 1000:
            start, end = start or date(1970, 1, 1), end or date.today()
            if start >= end:
                raise Problem("GitHub 单日搜索结果超出 1000 条，已停止更新")
            mid = start + (end - start) // 2
            rows = search(kind, query, start=start, end=mid)
            rows += search(kind, query, start=mid + timedelta(days=1), end=end)
        else:
            for page in range(2, (total + 99) // 100 + 1):
                size, batch = get(page)
                require(size == total)
                rows.extend(batch)
        require(len(rows) == total)
        return rows

    profile = api(f"users/{USER}")
    require(profile["login"].casefold() == user)
    created_at = profile["created_at"]
    require(datetime.fromisoformat(created_at.replace("Z", "+00:00")).tzinfo is not None)
    repos, seen = {}, set()
    for repo in pages(f"users/{USER}/repos", type="owner", sort="full_name"):
        require(repo["id"] not in seen)
        seen.add(repo["id"])
        if repo["fork"] is False and repo["private"] is False:
            name = public_name(repo)
            require(name.split("/")[0].casefold() == user and name not in repos)
            repos[name] = number(repo["stargazers_count"])
    require(repos)

    author = f"author:{USER} is:public"
    external = f"{author} -user:{USER}"
    by_repo, seen = Counter(), set()
    for commit in search("commits", author):
        name = public_name(commit["repository"])
        key = (name.casefold(), commit["sha"])
        require(key not in seen)
        seen.add(key)
        by_repo[name] += 1
    issues = search("issues", external + " is:issue", count_only=True)

    extensions = {
        "go": "Go", "ts": "TypeScript", "tsx": "TypeScript", "cts": "TypeScript",
        "mts": "TypeScript", "py": "Python", "pyi": "Python", "rs": "Rust",
        "js": "JavaScript", "jsx": "JavaScript", "cjs": "JavaScript", "mjs": "JavaScript",
        "java": "Java", "kt": "Kotlin", "cs": "C#", "c": "C", "cpp": "C++",
        "cc": "C++", "hpp": "C++", "rb": "Ruby", "php": "PHP", "swift": "Swift",
        "dart": "Dart", "vue": "Vue", "html": "HTML", "css": "CSS", "sql": "SQL",
        "sh": "Shell", "ps1": "PowerShell", "lua": "Lua", "zig": "Zig", "ex": "Elixir",
    }

    def approved(path):
        # An unavailable, deleted, edited or dismissed review must not be quoted.
        try:
            review = api(path + "/reviews/6542688443")
            return (review["id"] == 6542688443 and review["state"] == "APPROVED"
                    and review["user"]["login"] == "Syngnat"
                    and "感谢高质量贡献！" in review["body"])
        except (Problem, KeyError, TypeError):
            return False

    adoptions = _Adoptions(api, profile)
    prs, seen = [], set()
    for item in search("issues", external + " is:pr"):
        num = number(item["number"])
        match = re.fullmatch(r"https://api\.github\.com/repos/([\w-]+)/([\w.-]+)",
                             item["repository_url"], flags=re.ASCII)
        require(match and match[1].casefold() != user and match[2] not in (".", "..") and num)
        repo = match[1] + "/" + match[2]
        path = f"repos/{repo}/pulls/{num}"
        require(path.casefold() not in seen)
        seen.add(path.casefold())
        # Read current state and stars together. A search result may be stale.
        pull = api(path)
        base = pull["base"]["repo"]
        require(public_name(base).casefold() == repo.casefold() and pull["number"] == num
                and pull["user"]["login"].casefold() == user and isinstance(pull["title"], str)
                and pull["state"] in ("open", "closed"))
        state = "merged" if pull["merged_at"] else pull["state"]
        count = number(pull["changed_files"])
        if count > 3000:
            raise Problem("GitHub 无法完整列出超过 3000 个文件的 PR")
        files, langs = set(), set()
        changes = []
        for change in pages(path + "/files", expected=count):
            filename = change["filename"]
            require(filename not in files)
            files.add(filename)
            if state == "closed" and count < 100:
                changes.append(change)
            ext = filename.rpartition(".")[2].lower() if "." in filename else ""
            if ext in extensions:
                langs.add(extensions[ext])
        entry = dict(repo=repo, number=num, title=pull["title"], state=state,
                     url=f"https://github.com/{repo}/pull/{num}",
                     stars=number(base["stargazers_count"]), languages=sorted(langs))
        if repo == "Syngnat/GoNavi" and num == 1802 and approved(path):
            entry["review"] = True
        adoptions.check(entry, pull, changes)
        prs.append(entry)
    # The public display name is optional. Continue querying and linking by login.
    display_name = (profile.get("name") or "").strip() or USER
    return dict(display_name=display_name, created_at=created_at, repos=repos, commits=sum(by_repo.values()),
                by_repo=dict(by_repo), issues=issues, prs=prs)


def clean(value):
    # API titles are plain text, never HTML or workflow commands.
    if not isinstance(value, str):
        raise Problem("公开记录标题不完整")
    return " ".join("".join(ch if not unicodedata.category(ch).startswith("C") else " "
                            for ch in value).split())


def crop(value, limit):
    width = 0
    for i, ch in enumerate(value):
        width += 2 if unicodedata.east_asian_width(ch) in "WFA" or ch in "WM" else 1
        if width > limit:
            return value[:max(0, i-1)].rstrip() + "…"
    return value


def workshop(sid):
    """Read the owner's entire catalogue. Only public Workshop entries may leave this function."""
    key = (os.getenv("STEAM_API_KEY") or os.getenv("STEAM_WEB_API_KEY") or "").strip()
    if not key:
        raise Problem("缺少 STEAM_API_KEY，请检查仓库的 Actions secrets")
    items, seen, total = {}, set(), None
    for page in range(1, 101):
        query = urlencode(dict(steamid=sid, appid=0, type="myfiles", filetype=0,
                               page=page, numperpage=30, return_vote_data="false"))
        data = fetch(STEAM + "/IPublishedFileService/GetUserFiles/v1/?" + query,
                     "Steam GetUserFiles", headers={"x-webapi-key": key})["response"]
        if total is None:
            total = number(data["total"])
        rows = data.get("publishedfiledetails")
        if (not rows or data["total"] != total or data["startindex"] != len(seen) + 1
                or len(seen) + len(rows) > total):
            raise Problem("Steam 作品分页不完整或在更新中，请稍后重试")
        for row in rows:
            fid = str(row["publishedfileid"])
            if not re.fullmatch(r"[0-9]+", fid) or fid in seen or row["result"] != 1:
                raise Problem("Steam 作品重复或缺少明细，请稍后重试")
            seen.add(fid)
            # Even with filetype=0, the authenticated owner's list includes nonpublic records.
            if (number(row["visibility"]) != 0 or number(row["file_type"]) != 0
                    or row["banned"] is not False or str(row["creator"]) != sid):
                continue
            items[fid] = dict(title=clean(row["title"]), game=number(row["consumer_appid"]),
                              active=number(row["subscriptions"]),
                              lifetime=number(row["lifetime_subscriptions"]),
                              favorites=number(row["favorited"]), views=number(row["views"]))
        if len(seen) == total:
            break
    if not items or len(seen) != total:
        raise Problem("Steam 没有完整的公开作品数据，已保留原记录")
    stats = {k: sum(v[k] for v in items.values()) for k in ("active", "lifetime", "favorites", "views")}
    stats["items"] = len(items)
    stats["games"] = len({item["game"] for item in items.values()})
    return stats, items


# Simple Icons (CC0), https://github.com/simple-icons/simple-icons/tree/develop/icons
# Store the vector paths here for offline rendering in both GitHub and the preview.
LOGOS = {
    "GitHub": "M12 .297c-6.63 0-12 5.373-12 12 0 5.303 3.438 9.8 8.205 11.385.6.113.82-.258.82-.577 0-.285-.01-1.04-.015-2.04-3.338.724-4.042-1.61-4.042-1.61C4.422 18.07 3.633 17.7 3.633 17.7c-1.087-.744.084-.729.084-.729 1.205.084 1.838 1.236 1.838 1.236 1.07 1.835 2.809 1.305 3.495.998.108-.776.417-1.305.76-1.605-2.665-.3-5.466-1.332-5.466-5.93 0-1.31.465-2.38 1.235-3.22-.135-.303-.54-1.523.105-3.176 0 0 1.005-.322 3.3 1.23.96-.267 1.98-.399 3-.405 1.02.006 2.04.138 3 .405 2.28-1.552 3.285-1.23 3.285-1.23.645 1.653.24 2.873.12 3.176.765.84 1.23 1.91 1.23 3.22 0 4.61-2.805 5.625-5.475 5.92.42.36.81 1.096.81 2.22 0 1.606-.015 2.896-.015 3.286 0 .315.21.69.825.57C20.565 22.092 24 17.592 24 12.297c0-6.627-5.373-12-12-12",
    "Steam Workshop": "M11.979 0C5.678 0 .511 4.86.022 11.037l6.432 2.658c.545-.371 1.203-.59 1.912-.59.063 0 .125.004.188.006l2.861-4.142V8.91c0-2.495 2.028-4.524 4.524-4.524 2.494 0 4.524 2.031 4.524 4.527s-2.03 4.525-4.524 4.525h-.105l-4.076 2.911c0 .052.004.105.004.159 0 1.875-1.515 3.396-3.39 3.396-1.635 0-3.016-1.173-3.331-2.727L.436 15.27C1.862 20.307 6.486 24 11.979 24c6.627 0 11.999-5.373 11.999-12S18.605 0 11.979 0zM7.54 18.21l-1.473-.61c.262.543.714.999 1.314 1.25 1.297.539 2.793-.076 3.332-1.375.263-.63.264-1.319.005-1.949s-.75-1.121-1.377-1.383c-.624-.26-1.29-.249-1.878-.03l1.523.63c.956.4 1.409 1.5 1.009 2.455-.397.957-1.497 1.41-2.454 1.012H7.54zm11.415-9.303c0-1.662-1.353-3.015-3.015-3.015-1.665 0-3.015 1.353-3.015 3.015 0 1.665 1.35 3.015 3.015 3.015 1.663 0 3.015-1.35 3.015-3.015zm-5.273-.005c0-1.252 1.013-2.266 2.265-2.266 1.249 0 2.266 1.014 2.266 2.266 0 1.251-1.017 2.265-2.266 2.265-1.253 0-2.265-1.014-2.265-2.265z",
}

# 20x20 outline pictograms for the secondary metrics.
ICONS = {
    "Commits": "M1 10h4.5m9 0H19M5.5 10a4.5 4.5 0 1 0 9 0 4.5 4.5 0 1 0-9 0",
    "Issues": "M2 10a8 8 0 1 0 16 0 8 8 0 1 0-16 0 M9 10a1 1 0 1 0 2 0 1 1 0 1 0-2 0",
    "Stars": "M10 1.4l2.7 5.5 6.1.9-4.4 4.3 1 6.1-5.4-2.9-5.4 2.9 1-6.1L1.2 7.8l6.1-.9Z",
    "Lifetime subs": "M10 2v11m-4-4 4 4 4-4M2.5 13v3q0 1.5 1.5 1.5h12q1.5 0 1.5-1.5v-3",
    "Favorites": "M10 17.6C8.6 16.5 1.5 11.4 1.5 7.3A4.6 4.6 0 0 1 10 4.8 4.6 4.6 0 0 1 18.5 7.3C18.5 11.4 11.4 16.5 10 17.6Z",
    "Views": "M1 10Q10-3 19 10 10 23 1 10ZM7 10a3 3 0 1 0 6 0 3 3 0 1 0-6 0",
    "Merged": "M5 6V14M5 6C5 13 9 15 13 15M3 4a2 2 0 1 0 4 0 2 2 0 1 0-4 0M3 16a2 2 0 1 0 4 0 2 2 0 1 0-4 0M13 15a2 2 0 1 0 4 0 2 2 0 1 0-4 0",
}


def city():
    """A sunset skyline with fixed windows. No network assets, tracking, or random churn."""
    rng = Random(73)
    layers = ['<circle cx="309" cy="95" r="37" fill="url(#sun)"/>',
              '<path fill="#ffdda9" opacity=".5" d="M213 89h82l-58 1zm122-6h67l-31 1zm-97 16h72l-68 1z"/>']
    for depth, (fill, glow) in enumerate([("#795797", "#ec9fbd"), ("#423778", "#efadd4"),
                                          ("#272752", "#deaeff"), ("#141934", "#c3a0ff")]):
        x, windows = 138, []
        while x < 419:
            w = rng.randrange(7, 16) + 2 * depth
            y = 118 + 13 * depth - rng.randrange(5, 28) + (16 if 267 < x < 340 else 0)
            if depth == 2 and x > 335:
                y -= 18
            layers.append(f'<path fill="{fill}" d="M{x} 170V{y}h{w}V170Z"/>')
            if depth and rng.random() < .45:
                layers.append(f'<path fill="{fill}" d="M{x+3} {y}v-4h{w-7}v4Z"/>')
            for col in range(x+3, x+w-1, 4):
                for top in range(y+4, min(y+17, 165), 5):
                    if rng.random() < .33:
                        windows.append(f"M{col} {top}h2")
            x += w-1
        layers.append(f'<path d="{"".join(windows)}" fill="none" stroke="{glow}" stroke-width="1.7" opacity=".8"/>')
        if depth == 1:
            layers.append("""
<path fill="#2e2863" d="M239 145V81l6-3V67h2V54h1v12h6v5h4v64zm17 0V96h10v-8h1v8h4v49zm94 0V75l20-6v68zm22 0V92h6V81h1v11h7v53z"/>
<path fill="#514080" d="M251 79l7-8v57h-7zM350 75l7 2v47h-7z"/>
<path stroke="#ffacea" stroke-width="1.35" d="M247 54h1m-5 30h4m6-4h3m-3 4h3m-3 4h3m-3 12h3m6 3h6m-5 4h3m87-27h3m-3 5h3m10-6h2m-3 9h2m-3 4h2m10 6h5"/>
<path fill="#272453" d="M325 136l-6-29h-2v-3h2l2-5 4-25 1-9 1 9 4 25 2 5h2v3h-2l-6 29Z"/>
<path fill="#ffadc3" d="M325 84h2l1 8h-4zM322 99h8l2 5h-12z"/>
<path stroke="#31275f" stroke-width="3" d="M319 111l-8 26m22-26 8 26"/>""")
    layers.append("""<path fill="#11152a" d="M200 169v-14h34v-8h57v7h45v-4h35v-13h13v7h36v25Z"/>
<path stroke="#14172c" stroke-width="1.2" fill="none" d="M214 129Q284 176 370 127Q399 143 422 137M370 128Q391 160 421 153"/>
<path fill="#11152a" d="M367 159v-36h5v36zM212 159v-34h4v34z"/>""")
    return "".join(layers)


def mountains():
    # Ring shadow, day/night terminator and a foreground ridge in three layers.
    layers = ["""
<g transform="translate(315 71) rotate(-22)">
  <ellipse rx="72" ry="10" fill="none" stroke="#8ee3fb" stroke-width="3" opacity=".65"/>
  <circle r="37" fill="url(#sun)"/>
  <path d="M-37 0A37 37 0 0 0 37 0Q4 16-37 4Z" fill="#20478c" opacity=".45"/>
  <path d="M-72 0A72 10 0 0 0 72 0" fill="none" stroke="#c3faff" stroke-width="3.4"/>
  <path d="M-82 0A82 12.8 0 0 0 82 0" fill="none" stroke="#b7edff" opacity=".68" stroke-width=".85"/>
</g>
<circle cx="242" cy="44" r="5" fill="#8ac9ff"/>
<circle cx="240" cy="45.5" r="4.4" fill="#244379"/>
<path fill="#437fa9" d="M160 148l64-55 14 10 15-5 25 16 18-11 13 5 18-13 22 20 54-31 23 25v60H160Z"/>
<path fill="#24598b" d="M155 151l64-41 17 6 28-28 17 18 9 3 25 15 29-19 10-3 22-24 23 23 9 3 12-11v75H155Z"/>
<path fill="#98e6f0" d="M228 124l36-36-4 13-9 3-1 7-7-1zm36-36 18 18-11-6 1 5-5-3zm80 17 10-3 22-24-5 15-7 4-4 10-3-2-12 6zm32-27 23 23-10-4-7-9 2 9-6-6Z"/>
<path fill="#163d69" d="M187 162l49-25 20-8 14-9 11-3 30 15 20-4 15-8 8-1 18-12 18-1 30-16v78H187Z"/>
<path fill="#102b50" d="M120 168v-4l84-52 77 26 35 9 48-15 56-16v52Z"/>"""]
    rng = Random(49)
    for color, offset in (("#122e51", 6), ("#0b1c36", 19)):
        trees = []
        for x in range(195, 427, 4):
            base = round(144 + offset - abs(x-315)*.26 + rng.randrange(5))
            h = rng.randrange(5, 15) + max(0, x-355)//5
            trees.append(f'M{x} {base-h}l-2 {h//2}h1l-3 {h//2}h8l-3 -{h//2}h1Z')
            trees.append(f'M{x-2} {base-3}V170h5V{base-3}Z')
        layers.append(f'<path fill="{color}" d="{"".join(trees)}"/>')
    return "".join(layers)




def landscape(steam):
    sky = ("#0d1837", "#295792", "#61c5d7") if steam else ("#1c163c", "#724b9f", "#fc978f")
    light = ("#e0ffff", "#77cefa", "#3160bb") if steam else ("#ffe3a5", "#ffc28d", "#f183a5")
    parts = [f"""<defs>
 <linearGradient id="sky" x2="0" y2="1">
  <stop stop-color="{sky[0]}"/><stop offset=".46" stop-color="{sky[1]}"/><stop offset=".8" stop-color="{sky[2]}"/>
 </linearGradient>
 <linearGradient id="sun" x2=".25" y2="1">
  <stop stop-color="{light[0]}"/><stop offset=".44" stop-color="{light[1]}"/><stop offset="1" stop-color="{light[2]}"/>
 </linearGradient>
 <radialGradient id="halo">
  <stop stop-color="{light[1]}" stop-opacity=".55"/><stop offset="1" stop-color="{light[1]}" stop-opacity="0"/>
 </radialGradient>
</defs>
<g transform="translate(-5 8) scale(.83 .92)">
<rect width="420" height="168" fill="url(#sky)"/>
<circle cx="315" cy="{71 if steam else 95}" r="100" fill="url(#halo)"/>"""]
    rng = Random(11 if steam else 5)
    for i in range(55):
        x, y = rng.randint(155, 418), rng.randint(4, 88)
        parts.append(f'<circle cx="{x}" cy="{y}" r="{rng.choice((.45,.65,.95))}" fill="#fff" opacity="{rng.choice((.4,.65,.9))}"/>')
    parts.append('<path fill="#fff" d="M248 20l1 3 3 1-3 1-1 3-1-3-3-1 3-1ZM389 29l1 2 2 1-2 1-1 2-1-2-2-1 2-1Z"/>')
    parts.append('<path d="M195 63l47-28-45 29Z M356 50l36-19-35 20Z" opacity=".54" fill="#eff7ff"/>')
    parts.append(mountains() if steam else city())
    return "".join(parts) + "</g>"


def pull_status(pr):
    """Keep the GitHub state intact while displaying verified adoptions separately."""
    sha = pr.get("adopted_sha")
    if pr["state"] == "closed" and isinstance(sha, str) and re.fullmatch(r"[a-fA-F0-9]{40}", sha):
        return "adopted"
    return pr["state"]


# Reference metric: https://github.com/Sagargupta16/oss-contributions-card-action/blob/9ddba621c1c7f5b814de06d823732e6145ceb6ff/oss_contributions_card.py#L366-L385
def reach(rows, *, include_adopted=False):
    accepted = {r["repo"].casefold(): r["stars"] for r in rows
                if r["state"] == "merged" or (include_adopted and pull_status(r) == "adopted")}
    return len(accepted), sum(accepted.values())


font='Segoe UI, -apple-system, BlinkMacSystemFont, Arial, Microsoft YaHei, sans-serif'
def text(x,y,t,size,weight=450,color="#fafaff",spacing=0,align="start"):
    return f'<text x="{x}" y="{y}" font-size="{size}" font-weight="{weight}" fill="{color}" letter-spacing="{spacing}" text-anchor="{align}">{escape(str(t))}</text>'
def line(x,y,d,col="#fff",scale=1,stroke=1.7):
    return f'<path transform="translate({x} {y}) scale({scale})" stroke="{col}" fill="none" stroke-width="{stroke}" stroke-linejoin="round" stroke-linecap="round" d="{d}"/>'
def svg(title,body,w=340,h=240):
    return f'<svg xmlns="http://www.w3.org/2000/svg" width="{w}" height="{h}" viewBox="0 0 {w} {h}"><title>{escape(title)}</title><g font-family="{font}" style="font-variant-numeric:tabular-nums">{body}</g></svg>'


def bridge():
    """Suspension bridge above a warm sunset and its reflection."""
    rng=Random(87)
    a=['''<defs>
    <linearGradient id="sunset" x2="0" y2="1"><stop stop-color="#2d1934"/><stop offset=".37" stop-color="#aa4e57"/><stop offset=".69" stop-color="#ffc17a"/><stop offset=".72" stop-color="#aa5c68"/><stop offset="1" stop-color="#2a192f"/></linearGradient>
    <linearGradient id="disc" x2="0" y2="1"><stop stop-color="#ffedbb"/><stop offset=".95" stop-color="#ffbe68"/></linearGradient>
    <radialGradient id="fire"><stop stop-color="#ffc763" stop-opacity=".75"/><stop offset="1" stop-color="#fc9955" stop-opacity="0"/></radialGradient>
    </defs>
    <path fill="url(#sunset)" d="M0 0H340V165H0Z"/>
    <circle cx="245" cy="83" r="85" fill="url(#fire)"/>
    <circle cx="245" cy="83" r="31" fill="url(#disc)"/>
    <path fill="#ffe0ad" opacity=".62" d="M139 65h97l-54 2zM230 86h91l-29 2zM273 77h65l-43 1z"/>
    <path fill="#a0525d" d="M119 112l66-23 32 18 37 4 57-30 17 2 12-14v50H119Z"/>
    <path fill="#663654" d="M152 118l49-11 8 3 23-2 27 5 81-25v31H152Z"/>''']
    for i in range(25):
        a.append(f'<circle cx="{rng.randrange(125,335)}" cy="{rng.randrange(3,67)}" r="{rng.choice([.6,.85,1])}" opacity=".63" fill="#fff2c8"/>')
    for i in range(29):
        a.append(f'<path d="M{rng.randrange(216,255)} {rng.randrange(119,150)}h{rng.randrange(5,36)}" stroke="#ffb577" opacity=".45"/>')
    a.append('''<path fill="#3a233d" d="M142 119v-12l32-9 28 14 6 7zM276 119l64-21v21z"/>
    <path fill="#271d36" d="M190 129l2-61h3l2 61zm10 0 2-61h3l2 61zm78 2 3-88h4l2 88zm14 0 3-88h4l2 88z"/>
    <path fill="none" stroke="#2b1b34" stroke-width="4" d="M282 52h16m-16 11h15m-15 11h15m-15 12h15M193 74h10m-10 9h10"/>
    <path stroke="#321d32" stroke-width="1.8" fill="none" d="M134 100Q162 101 193 70Q227 128 283 45Q306 84 350 87M203 70Q241 127 297 45"/>
    <path fill="#25182f" d="M125 104l215-15v6l-215 14z"/>
    <path d="M163 103L340 90" stroke="#fec988" stroke-dasharray="1.5 5" stroke-width="1.3"/>
    <path stroke="#321f37" stroke-width="1.2" d="M211 89v11m7-8v8m7-6v5m8-6v6m7-9v8m7-12v11m7-16v15m8-22v22m7-31v30m7-39v38m31-25v22m8-16v15m8-11v11m8-9v9"/>
    <path fill="#271c30" d="M290 125l50-18v52h-60zM150 103l51 20 23 38h-74z"/>
    <path fill="#ffac6c" d="M281 43h4v2h-4zm14 0h4v2h-4zM192 68h3v1h-3z"/>
    <path fill="#fff0d8" d="M217 27l1 3 3 1-3 1-1 3-1-3-3-1 3-1zM240 43l39-22-38 23z"/>''')
    return ''.join(a)

repoicon="M4 17V4Q4 2 6 2H17V18H6A2 2 0 0 1 6 14H17M8 6h5"
pricon="M5 6v8M3 4a2 2 0 1 0 4 0 2 2 0 1 0-4 0M3 16a2 2 0 1 0 4 0 2 2 0 1 0-4 0M13 16a2 2 0 1 0 4 0 2 2 0 1 0-4 0M15 14V7q0-3-3-3H9m2.5-2.5L9 4l2.5 2.5"


def art(name):
    return bridge() if name=="prs" else landscape(name=="workshop")


def make_card(name,title,base,accent,primary,subtitle,values):
    a=[f'''<defs><clipPath id="frame"><rect width="340" height="240" rx="16"/></clipPath>
    <linearGradient id="shade"><stop stop-color="{base}"/><stop offset=".28" stop-color="{base}" stop-opacity=".96"/><stop offset=".49" stop-color="{base}" stop-opacity=".77"/><stop offset=".72" stop-color="{base}" stop-opacity=".04"/></linearGradient>
    <linearGradient id="dark" x2="0" y2="1"><stop stop-color="{base}" stop-opacity="0"/><stop offset="1" stop-color="{base}"/></linearGradient></defs>
    <g clip-path="url(#frame)"><rect width="340" height="240" fill="{base}"/>''',art(name),
       f'''<rect width="340" height="166" fill="url(#shade)"/>
       <rect y="111" width="340" height="55" fill="url(#dark)"/>
       <rect y="166" width="340" height="74" fill="{base}"/>
       <path d="M18 163h304" stroke="#fff" opacity=".13"/>
       ''' ]
    if name=='prs':
        a.append(line(19,16,pricon,'#fff',1.32,1.9))
    else:
        a.append(f'<path transform="translate(19 17) scale(1.04)" fill="white" d="{LOGOS[title]}"/>')
    a+= [text(54,36,title,17,630,spacing=-.25),hero_text(name, primary),
          text(20,132,subtitle,14.2,520,"#eceef8")]
    for x,(ico,v,label) in zip([19,131,234],values):
        color=('#bd98ff' if label=='Merged' else '#68d8a6' if label=='Open' else accent)
        a+= [line(x,182,ico,color,.83),text(x+21,198,v,min(18.5,128/len(str(v))),650,spacing=-.4),
             text(x,221,label,12.7,450,'#c1c8dc')]
    a+=['</g><rect x=".5" y=".5" width="339" height="239" rx="15.5" fill="none" stroke="#b2c9ea" opacity=".17"/>']
    alt=title+" · "+primary+" "+subtitle+" · "+", ".join(f"{l} {n}" for _,n,l in values)
    return svg(alt,''.join(a))

# Tiny original game-themed illustrations to keep every SVG fully self-contained.
games_info = {
    281990: ("Stellaris", "#274b89", "#112449", "#93e4ff",
             '<path d="M5 7h4M7 5v4M27 28h2m-1-1v2" stroke="#dcf4ff"/><circle cx="18" cy="18" r="9" fill="url(#emblem)"/><ellipse cx="18" cy="18" rx="16" ry="3" transform="rotate(-35 18 18)" fill="none" stroke="#d5f6ff" stroke-width="1.6"/><path fill="#dffaff" d="M26 3l1 2 3 1-3 1-1 3-1-3-3-1 3-1Z"/>'),
    394360: ("Hearts of Iron IV", "#46645d", "#1c342f", "#dbedaf",
             '<path d="M8 7l10-2 10 2v12q-1 6-10 12Q9 25 8 19Z" fill="#233e35" stroke="#daedb1" stroke-width="1.3"/><path fill="url(#emblem)" d="M18 8l1.5 3.4 4 .3-3 2.6 1 3.8-3.5-2-3.5 2 1-3.8-3-2.6 4-.3Z"/><path stroke="#deedb2" fill="none" stroke-width="2" d="m12 19 6 3 6-3m-10 5 4 2 4-2"/>'),
    1158310: ("Crusader Kings III", "#79412f", "#411d29", "#ffcd77",
              '<path d="M6 11l6.5 5.5L18 8l5.5 8.5L30 11l-3.5 12h-17Z" fill="url(#emblem)"/><path fill="#ffdb94" d="M10 25h16v2H10Z"/><path fill="#8c412a" d="m18 14 2.5 4-2.5 3-2.5-3Z"/><g fill="#ffe0aa"><circle cx="6" cy="10" r="1.4"/><circle cx="18" cy="7" r="1.5"/><circle cx="30" cy="10" r="1.4"/></g>'),
    529340: ("Victoria 3", "#415b88", "#242241", "#f9db9e",
             '<path stroke="#e9ce97" fill="none" d="M8 8Q-1 24 18 30Q37 24 28 8M7 16l4-4M8 21l3-4M29 16l-4-4M28 21l-3-4"/><path fill="url(#emblem)" d="M9 9h7v1h-1l4 11 4-11h-2V9h6v1h-2l-6 16h-2l-6-16h-2Z"/>'),
    838350: ("The Scroll of Taiwu", "#466677", "#132d3a", "#8ee2e0",
             '<circle cx="18" cy="18" r="11" fill="#1b3543" stroke="#b7f5fb"/><path fill="#b7f5fb" d="M18 7a11 11 0 0 0 0 22a5.5 5.5 0 0 1 0-11a5.5 5.5 0 0 0 0-11"/><circle cx="18" cy="12.5" r="1.5" fill="#183446"/><circle cx="18" cy="23.5" r="1.5" fill="#b7f5fb"/>'),
}

# Brand marks from Simple Icons, CC0.
BRANDS = {'Go': 'M1.811 10.231c-.047 0-.058-.023-.035-.059l.246-.315c.023-.035.081-.058.128-.058h4.172c.046 0 .058.035.035.07l-.199.303c-.023.036-.082.07-.117.07zM.047 11.306c-.047 0-.059-.023-.035-.058l.245-.316c.023-.035.082-.058.129-.058h5.328c.047 0 .07.035.058.07l-.093.28c-.012.047-.058.07-.105.07zm2.828 1.075c-.047 0-.059-.035-.035-.07l.163-.292c.023-.035.07-.07.117-.07h2.337c.047 0 .07.035.07.082l-.023.28c0 .047-.047.082-.082.082zm12.129-2.36c-.736.187-1.239.327-1.963.514-.176.046-.187.058-.34-.117-.174-.199-.303-.327-.548-.444-.737-.362-1.45-.257-2.115.175-.795.514-1.204 1.274-1.192 2.22.011.935.654 1.706 1.577 1.835.795.105 1.46-.175 1.987-.77.105-.13.198-.27.315-.434H10.47c-.245 0-.304-.152-.222-.35.152-.362.432-.97.596-1.274a.315.315 0 01.292-.187h4.253c-.023.316-.023.631-.07.947a4.983 4.983 0 01-.958 2.29c-.841 1.11-1.94 1.8-3.33 1.986-1.145.152-2.209-.07-3.143-.77-.865-.655-1.356-1.52-1.484-2.595-.152-1.274.222-2.419.993-3.424.83-1.086 1.928-1.776 3.272-2.02 1.098-.2 2.15-.07 3.096.571.62.41 1.063.97 1.356 1.648.07.105.023.164-.117.2m3.868 6.461c-1.064-.024-2.034-.328-2.852-1.029a3.665 3.665 0 01-1.262-2.255c-.21-1.32.152-2.489.947-3.529.853-1.122 1.881-1.706 3.272-1.95 1.192-.21 2.314-.095 3.33.595.923.63 1.496 1.484 1.648 2.605.198 1.578-.257 2.863-1.344 3.962-.771.783-1.718 1.273-2.805 1.495-.315.06-.63.07-.934.106zm2.78-4.72c-.011-.153-.011-.27-.034-.387-.21-1.157-1.274-1.81-2.384-1.554-1.087.245-1.788.935-2.045 2.033-.21.912.234 1.835 1.075 2.21.643.28 1.285.244 1.905-.07.923-.48 1.425-1.228 1.484-2.233z', 'TypeScript': 'M1.125 0C.502 0 0 .502 0 1.125v21.75C0 23.498.502 24 1.125 24h21.75c.623 0 1.125-.502 1.125-1.125V1.125C24 .502 23.498 0 22.875 0zm17.363 9.75c.612 0 1.154.037 1.627.111a6.38 6.38 0 0 1 1.306.34v2.458a3.95 3.95 0 0 0-.643-.361 5.093 5.093 0 0 0-.717-.26 5.453 5.453 0 0 0-1.426-.2c-.3 0-.573.028-.819.086a2.1 2.1 0 0 0-.623.242c-.17.104-.3.229-.393.374a.888.888 0 0 0-.14.49c0 .196.053.373.156.529.104.156.252.304.443.444s.423.276.696.41c.273.135.582.274.926.416.47.197.892.407 1.266.628.374.222.695.473.963.753.268.279.472.598.614.957.142.359.214.776.214 1.253 0 .657-.125 1.21-.373 1.656a3.033 3.033 0 0 1-1.012 1.085 4.38 4.38 0 0 1-1.487.596c-.566.12-1.163.18-1.79.18a9.916 9.916 0 0 1-1.84-.164 5.544 5.544 0 0 1-1.512-.493v-2.63a5.033 5.033 0 0 0 3.237 1.2c.333 0 .624-.03.872-.09.249-.06.456-.144.623-.25.166-.108.29-.234.373-.38a1.023 1.023 0 0 0-.074-1.089 2.12 2.12 0 0 0-.537-.5 5.597 5.597 0 0 0-.807-.444 27.72 27.72 0 0 0-1.007-.436c-.918-.383-1.602-.852-2.053-1.405-.45-.553-.676-1.222-.676-2.005 0-.614.123-1.141.369-1.582.246-.441.58-.804 1.004-1.089a4.494 4.494 0 0 1 1.47-.629 7.536 7.536 0 0 1 1.77-.201zm-15.113.188h9.563v2.166H9.506v9.646H6.789v-9.646H3.375z', 'Python': 'M11.858 0c-.978.005-1.913.088-2.736.234C6.7.662 6.26 1.558 6.26 3.21v2.182h5.725v.727H4.111c-1.664 0-3.121 1-3.577 2.903-.526 2.181-.549 3.542 0 5.82.407 1.694 1.379 2.902 3.043 2.902h1.969v-2.616c0-1.89 1.635-3.557 3.576-3.557h5.72c1.591 0 2.862-1.31 2.862-2.91v-5.45c0-1.553-1.309-2.718-2.863-2.977A18 18 0 0 0 11.858 0M8.762 1.755c.591 0 1.074.491 1.074 1.095 0 .601-.483 1.087-1.074 1.087A1.08 1.08 0 0 1 7.688 2.85c0-.604.48-1.095 1.074-1.095m9.656 4.364v2.543c0 1.971-1.671 3.63-3.577 3.63H9.122c-1.566 0-2.862 1.34-2.862 2.91v5.452c0 1.551 1.349 2.464 2.862 2.91 1.813.532 3.55.628 5.72 0 1.44-.418 2.862-1.258 2.862-2.91V18.47h-5.719v-.727h8.582c1.664 0 2.284-1.16 2.862-2.903.598-1.793.573-3.518 0-5.819-.41-1.656-1.196-2.903-2.862-2.903zm-3.216 13.807a1.08 1.08 0 0 1 1.074 1.088c0 .604-.48 1.094-1.074 1.094-.592 0-1.075-.49-1.075-1.094 0-.601.483-1.088 1.075-1.088', 'Rust': 'M23.8346 11.7033l-1.0073-.6236a13.7268 13.7268 0 00-.0283-.2936l.8656-.8069a.3483.3483 0 00-.1154-.578l-1.1066-.414a8.4958 8.4958 0 00-.087-.2856l.6904-.9587a.3462.3462 0 00-.2257-.5446l-1.1663-.1894a9.3574 9.3574 0 00-.1407-.2622l.49-1.0761a.3437.3437 0 00-.0274-.3361.3486.3486 0 00-.3006-.154l-1.1845.0416a6.7444 6.7444 0 00-.1873-.2268l.2723-1.153a.3472.3472 0 00-.417-.4172l-1.1532.2724a14.0183 14.0183 0 00-.2278-.1873l.0415-1.1845a.3442.3442 0 00-.49-.328l-1.076.491c-.0872-.0476-.1742-.0952-.2623-.1407l-.1903-1.1673A.3483.3483 0 0016.256.955l-.9597.6905a8.4867 8.4867 0 00-.2855-.086l-.414-1.1066a.3483.3483 0 00-.5781-.1154l-.8069.8666a9.2936 9.2936 0 00-.2936-.0284L12.2946.1683a.3462.3462 0 00-.5892 0l-.6236 1.0073a13.7383 13.7383 0 00-.2936.0284L9.9803.3374a.3462.3462 0 00-.578.1154l-.4141 1.1065c-.0962.0274-.1903.0567-.2855.086L7.744.955a.3483.3483 0 00-.5447.2258L7.009 2.348a9.3574 9.3574 0 00-.2622.1407l-1.0762-.491a.3462.3462 0 00-.49.328l.0416 1.1845a7.9826 7.9826 0 00-.2278.1873L3.8413 3.425a.3472.3472 0 00-.4171.4171l.2713 1.1531c-.0628.075-.1255.1509-.1863.2268l-1.1845-.0415a.3462.3462 0 00-.328.49l.491 1.0761a9.167 9.167 0 00-.1407.2622l-1.1662.1894a.3483.3483 0 00-.2258.5446l.6904.9587a13.303 13.303 0 00-.087.2855l-1.1065.414a.3483.3483 0 00-.1155.5781l.8656.807a9.2936 9.2936 0 00-.0283.2935l-1.0073.6236a.3442.3442 0 000 .5892l1.0073.6236c.008.0982.0182.1964.0283.2936l-.8656.8079a.3462.3462 0 00.1155.578l1.1065.4141c.0273.0962.0567.1914.087.2855l-.6904.9587a.3452.3452 0 00.2268.5447l1.1662.1893c.0456.088.0922.1751.1408.2622l-.491 1.0762a.3462.3462 0 00.328.49l1.1834-.0415c.0618.0769.1235.1528.1873.2277l-.2713 1.1541a.3462.3462 0 00.4171.4161l1.153-.2713c.075.0638.151.1255.2279.1863l-.0415 1.1845a.3442.3442 0 00.49.327l1.0761-.49c.087.0486.1741.0951.2622.1407l.1903 1.1662a.3483.3483 0 00.5447.2268l.9587-.6904a9.299 9.299 0 00.2855.087l.414 1.1066a.3452.3452 0 00.5781.1154l.8079-.8656c.0972.0111.1954.0203.2936.0294l.6236 1.0073a.3472.3472 0 00.5892 0l.6236-1.0073c.0982-.0091.1964-.0183.2936-.0294l.8069.8656a.3483.3483 0 00.578-.1154l.4141-1.1066a8.4626 8.4626 0 00.2855-.087l.9587.6904a.3452.3452 0 00.5447-.2268l.1903-1.1662c.088-.0456.1751-.0931.2622-.1407l1.0762.49a.3472.3472 0 00.49-.327l-.0415-1.1845a6.7267 6.7267 0 00.2267-.1863l1.1531.2713a.3472.3472 0 00.4171-.416l-.2713-1.1542c.0628-.0749.1255-.1508.1863-.2278l1.1845.0415a.3442.3442 0 00.328-.49l-.49-1.076c.0475-.0872.0951-.1742.1407-.2623l1.1662-.1893a.3483.3483 0 00.2258-.5447l-.6904-.9587.087-.2855 1.1066-.414a.3462.3462 0 00.1154-.5781l-.8656-.8079c.0101-.0972.0202-.1954.0283-.2936l1.0073-.6236a.3442.3442 0 000-.5892zm-6.7413 8.3551a.7138.7138 0 01.2986-1.396.714.714 0 11-.2997 1.396zm-.3422-2.3142a.649.649 0 00-.7715.5l-.3573 1.6685c-1.1035.501-2.3285.7795-3.6193.7795a8.7368 8.7368 0 01-3.6951-.814l-.3574-1.6684a.648.648 0 00-.7714-.499l-1.473.3158a8.7216 8.7216 0 01-.7613-.898h7.1676c.081 0 .1356-.0141.1356-.088v-2.536c0-.074-.0536-.0881-.1356-.0881h-2.0966v-1.6077h2.2677c.2065 0 1.1065.0587 1.394 1.2088.0901.3533.2875 1.5044.4232 1.8729.1346.413.6833 1.2381 1.2685 1.2381h3.5716a.7492.7492 0 00.1296-.0131 8.7874 8.7874 0 01-.8119.9526zM6.8369 20.024a.714.714 0 11-.2997-1.396.714.714 0 01.2997 1.396zM4.1177 8.9972a.7137.7137 0 11-1.304.5791.7137.7137 0 011.304-.579zm-.8352 1.9813l1.5347-.6824a.65.65 0 00.33-.8585l-.3158-.7147h1.2432v5.6025H3.5669a8.7753 8.7753 0 01-.2834-3.348zm6.7343-.5437V8.7836h2.9601c.153 0 1.0792.1772 1.0792.8697 0 .575-.7107.7815-1.2948.7815zm10.7574 1.4862c0 .2187-.008.4363-.0243.651h-.9c-.09 0-.1265.0586-.1265.1477v.413c0 .973-.5487 1.1846-1.0296 1.2382-.4576.0517-.9648-.1913-1.0275-.4717-.2704-1.5186-.7198-1.8436-1.4305-2.4034.8817-.5599 1.799-1.386 1.799-2.4915 0-1.1936-.819-1.9458-1.3769-2.3153-.7825-.5163-1.6491-.6195-1.883-.6195H5.4682a8.7651 8.7651 0 014.907-2.7699l1.0974 1.151a.648.648 0 00.9182.0213l1.227-1.1743a8.7753 8.7753 0 016.0044 4.2762l-.8403 1.8982a.652.652 0 00.33.8585l1.6178.7188c.0283.2875.0425.577.0425.8717zm-9.3006-9.5993a.7128.7128 0 11.984 1.0316.7137.7137 0 01-.984-1.0316zm8.3389 6.71a.7107.7107 0 01.9395-.3625.7137.7137 0 11-.9405.3635z'}

APPROVAL = '<svg xmlns="http://www.w3.org/2000/svg" width="390" height="74" viewBox="0 0 420 80" role="img">\n    <title>GoNavi #1802 · Approved by Syngnat</title>\n    <rect width="420" height="80" fill="#221e39"/>\n    <path d="M18 0H402" stroke="#45385b"/>\n    <g font-family="Segoe UI, Arial, Microsoft YaHei, sans-serif"><path d="M3 10a7 7 0 1 0 14 0 7 7 0 0 0-14 0M7 10l2.2 2.2L13.5 8" transform="translate(18 43) scale(0.92)" stroke="#a7e2cc" stroke-width="1.85" stroke-linecap="round" stroke-linejoin="round" fill="none"/><text x="21" y="31" fill="#efe8ff" font-size="16" font-weight="600" letter-spacing="0" text-anchor="start">「感谢高质量贡献！」</text><text x="44" y="57" fill="#cdc1eb" font-size="13" font-weight="500" letter-spacing="0" text-anchor="start">Syngnat approved GoNavi #1802</text><path d="M0 10 10 0M1 0h9v9" transform="translate(388 35) scale(0.95)" stroke="#c5b7df" stroke-width="1.85" stroke-linecap="round" stroke-linejoin="round" fill="none"/></g></svg>'

# Short labels for lengthy titles. A renamed item falls back to its current API title.
SHORT = {
    "[ANK]四大飞升不互斥（4.6.*）": "四大飞升不互斥",
    "整合附庸国家（支持1.16.*）": "整合附庸国家",
    "行政制封臣的契约与独立(Contracts and Independence of Administrative Bannermen)": "行政制封臣的契约与独立",
    "[ANK]Accolade Rank Cap Increased to 9 - 勋号骑士等级上限9级": "勋号骑士等级上限 9 级",
    "禁止ai考古与探索星界裂隙（4.1.x）": "禁止 AI 考古与探索星界裂隙",
    "Marik的可成立或可释放国家扩展（汉化包）": "Marik 的可成立或可释放国家扩展",
    "[ANK]洋务运动、下南洋、军阀时代(大清风味扩展)v0.96": "洋务运动、下南洋、军阀时代",
    "全球防御委员会造核难度减小+buff增强/国策追加": "全球防御委员会造核难度减小",
    "[Ank] Trade Relics - 遗珍交易": "遗珍交易",
    "Sacred Band of Thebes(底比斯圣队)": "底比斯圣队",
    "Honor pointer Equal methods when NilPointersAreZero is enabled": "Honor custom Equal methods for nil pointers",
    "fix: index Codex assistant replies from rollout content": "Include Codex replies in session search",
    "Resolve relative log directories from the caller's working directory": "Resolve log paths from the caller’s folder",
    "Count each directed import cycle once in the module-level CLI": "Count each directed import cycle once",
    "🐛 fix(data-grid): 保留 SQLite 更新列名的首尾空格，避免右键置 NULL 写错列": "Prevent SQLite edits to the wrong column",
}


def count_text(n, label):
    return f"{n:,} {label}" + ("" if n == 1 else "s")


def pull_row(pr, index, group_size):
    status = pull_status(pr).title()
    adopted = status == "Adopted"
    color, muted, bg = {
        "Merged": ("#cba4ff", "#352455", "#1c1931"),
        "Adopted": ("#82ddfa", "#17435c", "#131f30"),
        "Open": ("#6cd7a1", "#12332e", "#141426"),
        "Closed": ("#ff979e", "#4c2339", "#191426"),
    }[status]
    owner, name = pr["repo"].split("/")
    title = clean(pr["title"])
    desc = crop(SHORT.get(title, title), 31 if adopted else 45)
    tag = f"#{pr['number']}"
    full = f"{pr['repo']} {tag} · {status} · {pr['stars']:,} stars · {title}"
    art = f'<rect width="420" height="87" fill="{bg}"/>'
    if index:
        art += '<path stroke="#2b2a42" d="M52 0h348"/>'
        art += line(28, 0, "M0 0v12", "#423d60", 1, 1.4)
    if index + 1 < group_size:
        art += line(28, 40, "M0 0v47", "#423d60", 1, 1.4)
    art += f'<circle cx="28" cy="26" r="13" fill="{muted}"/>'
    icon = ICONS["Commits"] if adopted else ICONS["Merged"] if status == "Merged" else pricon
    art += line(20, 18, icon, color, .8, 1.85)
    art += text(52, 30, crop(name, 22 if adopted else 24), 17, 650, spacing=-.25)
    art += line(324 if adopted else 318, 17, ICONS["Stars"], "#f8c76c", .8, 1.8)
    stars = f"{pr['stars']:,}"
    art += text(399, 30, stars, min(14, 96 / len(stars)) if adopted else 14,
                600, "#f3d399", align="end")
    art += text(52, 52, desc, 14, 430, "#d1d1e3")
    art += text(52, 73, status, 12.5, 600, color)
    if adopted:
        art += text(115, 73, crop(tag + "  ·  " + owner, 24), 12.5, 440, "#a7a8c4")
        art += f'<rect x="324" y="49" width="82" height="27" rx="8" fill="{muted}"/>'
        art += text(334, 67, "Commit", 12.5, 600, color)
        art += line(388, 57, "M0 10 10 0M1 0h9v9", color, .88, 1.5)
    else:
        art += text(108, 73, crop(tag + "  ·  " + owner, 36), 12.5, 440, "#a7a8c4")
        art += line(387, 62, "M0 10 10 0M1 0h9v9", "#9d9abc", 1, 1.45)
    return svg(full, art, 420, 87)


def add_game_icons(items):
    """Fetch public Steam community icons once per game. No API key goes to a CDN."""
    from base64 import b64encode
    from http.client import HTTPException

    ids = sorted({row["game"] for row in items.values()})
    games = {}
    client = build_opener(NoRedirect)
    headers = {"User-Agent": USER + "-profile/1.0"}
    # Icon delivery is optional. Limit its total time even if a CDN is unreachable.
    stop_at = time.monotonic() + 40

    def public_read(url, limit):
        remaining = stop_at - time.monotonic()
        if remaining <= 0:
            raise TimeoutError
        with client.open(Request(url, headers=headers), timeout=min(6, remaining)) as result:
            payload = result.read(limit + 1)
            if len(payload) > limit:
                raise ValueError
            return payload

    for pos in range(0, len(ids), 30):
        group = ids[pos:pos + 30]
        request = {"ids": [{"appid": appid} for appid in group],
                   "context": {"country_code": "US", "language": "english"},
                   "data_request": {"include_assets": True}}
        url = STEAM + "/IStoreBrowseService/GetItems/v1/?" + urlencode(
            {"input_json": json.dumps(request, separators=(",", ":"))})
        try:
            results = json.loads(public_read(url, 1_500_000))["response"]["store_items"]
            if not isinstance(results, list):
                continue
        except (OSError, ValueError, KeyError, TypeError, HTTPException):
            continue
        for row in results:
            if not isinstance(row, dict):
                continue
            appid = row.get("appid")
            if type(appid) is not int or appid not in group or appid in games:
                continue
            extra = games[appid] = {}
            if appid not in games_info and isinstance(row.get("name"), str):
                extra["game_name"] = clean(row["name"])
            assets = row.get("assets")
            icon = assets.get("community_icon") if isinstance(assets, dict) else None
            if not isinstance(icon, str) or not re.fullmatch(r"[A-Fa-f0-9]{40}", icon):
                continue
            for prefix in ("https://shared.fastly.steamstatic.com/community_assets/images/apps/",
                           "https://cdn.cloudflare.steamstatic.com/steamcommunity/public/images/apps/"):
                try:
                    jpeg = public_read(f"{prefix}{appid}/{icon}.jpg", 32768)
                    if jpeg.startswith(b"\xff\xd8\xff") and jpeg.endswith(b"\xff\xd9"):
                        extra["game_jpg"] = b64encode(jpeg).decode("ascii")
                        break
                except (OSError, ValueError, HTTPException):
                    continue
    for row in items.values():
        row.update(games.get(row["game"], {}))
    return sum("game_jpg" in extra for extra in games.values())


def steam_row(i, item, maximum):
    default = (f"Steam App {item['game']}", "#235786", "#102a41", "#89dbef",
               '<circle cx="18" cy="18" r="11" fill="url(#emblem)"/>')
    game, top, bottom, tone, glyph = games_info.get(item["game"], default)
    if item.get("game_name"):
        game = crop(item["game_name"], 40)
    if item.get("game_jpg"):
        glyph = ('<clipPath id="gameIcon"><rect width="36" height="36" rx="8"/></clipPath>'
                 '<image width="36" height="36" clip-path="url(#gameIcon)" '
                 f'href="data:image/jpeg;base64,{item["game_jpg"]}"/>')
    title = clean(item["title"])
    display = crop(SHORT.get(title, re.sub(r"^\[ank\]\s*", "", title, flags=re.I)), 29)
    amount = item["active"]
    full = f"{title} · {game} · {amount:,} active subscriptions"
    art = f"""<defs>
      <linearGradient id="tile" x2=".7" y2="1"><stop stop-color="{top}"/><stop offset="1" stop-color="{bottom}"/></linearGradient>
      <linearGradient id="emblem" x2=".25" y2="1"><stop stop-color="#fff8de"/><stop offset="1" stop-color="{tone}"/></linearGradient>
      <linearGradient id="rank"><stop stop-color="#438bfc"/><stop offset="1" stop-color="#7fe4fe"/></linearGradient>
    </defs><rect width="420" height="87" fill="#0c182b"/>"""
    if i:
        art += '<path d="M19 0h382" stroke="#1e3046"/>'
    art += text(24, 46, f"{i+1:02d}", 13, 650, "#8bddff" if i < 3 else "#90a5be", align="middle")
    art += f'<g transform="translate(42 21) scale(1.08)"><rect width="36" height="36" rx="9" fill="url(#tile)" stroke="{top}"/>{glyph}</g>'
    art += text(93, 32, display, 15, 600)
    art += text(399, 33, f"{amount:,}", 17, 650, "#f0f8ff", -.3, "end")
    art += text(93, 53, game, 12.5, 420, "#a4b9d0")
    art += line(387, 44, "M0 10 10 0M1 0h9v9", "#7a9ab8", 1, 1.45)
    art += '<rect x="93" y="65" width="306" height="4" rx="2" fill="#21334b"/>'
    if amount:
        art += f'<rect x="93" y="65" width="{306*amount/maximum:.2f}" height="4" rx="2" fill="url(#rank)"/>'
    return svg(full, art, 420, 87)


def search_link(terms, kind):
    return "https://github.com/search?" + urlencode({"q": terms, "type": kind})


def totals(gh):
    prs = gh["prs"]
    merged, merged_stars = reach(prs)
    accepted, accepted_stars = reach(prs, include_adopted=True)
    return dict(commits=gh["commits"], repos=len(gh["repos"]), stars=sum(gh["repos"].values()),
                issues=gh["issues"], prs=len(prs), projects=len({p["repo"].casefold() for p in prs}),
                merged=sum(p["state"] == "merged" for p in prs),
                open=sum(p["state"] == "open" for p in prs),
                closed=sum(p["state"] == "closed" for p in prs),
                adopted=sum(pull_status(p) == "adopted" for p in prs),
                merged_projects=merged, merged_project_stars=merged_stars,
                accepted_projects=accepted, accepted_project_stars=accepted_stars)


# The summary and every row share the same three 352-unit slots.
# Each lower image remains a separate link, without a Markdown table.
PANELS = ("#16162b", "#1d192a", "#0c192c")
ACCENTS = ("#c8abff", "#ffce9b", "#90dbff")
TINTS = ("#382d59", "#48283b", "#183b59")


def hero_text(name, primary):
    if name != "github":
        return text(18,104,primary,44,700,spacing=-1.2)
    # Retain the full display name in the SVG title and alt text.
    visible = crop(primary, 21)
    units = sum(1 if unicodedata.east_asian_width(c) in "WFA" or c in "WM" else
                .77 if c.isupper() else .60 for c in visible)
    size = min(32, round(252 / max(1, units), 1))
    return text(18,104,visible,size,700,spacing=-1.2 if size==32 else -.5)


def embedded(source, prefix, x, y, width, height):
    """Scope gradient and clipping IDs in a nested viewBox."""
    art = re.sub(r"<title>.*?</title>", "", source, flags=re.S)
    art = art[art.index(">")+1:art.rindex("</svg>")]
    art = art.replace('id="', f'id="{prefix}-').replace('url(#', f'url(#{prefix}-')
    box = re.search(r'viewBox="([^"]+)"', source)[1]
    return f'<svg x="{x}" y="{y}" width="{width}" height="{height}" viewBox="{box}" preserveAspectRatio="xMidYMid meet">{art}</svg>'


def workshop_toggle(count):
    """The native disclosure marker sits immediately before the blue label."""
    art = """<defs>
    <linearGradient id="sky" x2="1" y2=".2"><stop stop-color="#112a46"/>
    <stop offset=".75" stop-color="#17456b"/><stop offset="1" stop-color="#162f50"/></linearGradient>
    <clipPath id="trim"><rect x="4" y="8" width="313" height="45" rx="11"/></clipPath>
    </defs><g clip-path="url(#trim)"><rect x="4" y="8" width="313" height="45" fill="url(#sky)"/>
    <path fill="#25587d" d="M132 53l55-19 18 5 37-23 17 14 16-7 42 20v10Z"/>
    <path fill="#112d4d" d="M162 53l32-12 9 4 39-21 9 12 24-9 42 21v5Z"/>
    <path fill="#7198b4" opacity=".45" d="M229 24l13-8 9 8-10-4-2 3-2-2z"/>
    <path stroke="#a3d5ff" d="M202 15h1m14 4h1m-27-2h1m68-3h1m43 3h1"/>
    <rect x="257" y="19" width="48" height="23" rx="11.5" fill="#0c1e37" opacity=".86"/></g>"""
    art += f'<path d="{LOGOS["Steam Workshop"]}" transform="translate(18 20) scale(.9)" fill="#99deff"/>'
    art += text(50,36,"More Workshop items",15,610,"#eef8ff",-.15)
    art += text(281,35,f"{count:,}",13.5,650,"#9ae2ff",align="middle")
    return svg(f"More Workshop items · {count} · Ranks 06–{count+5:02d}",art,352,59)


def collection_bar(label, count, hint):
    """Single native disclosure marker, with a state-neutral label."""
    fade = "#392941"
    ink = "#ffca9d"
    base = "#191627"
    art = f'''<defs>
    <linearGradient id="ribbon"><stop stop-color="{base}"/><stop offset=".6" stop-color="{fade}"/><stop offset="1" stop-color="{base}"/></linearGradient>
    <clipPath id="clip"><rect x="6" y="9" width="1044" height="51" rx="12"/></clipPath>
    </defs><g clip-path="url(#clip)"><rect x="6" y="9" width="1044" height="51" fill="url(#ribbon)"/>'''
    art += line(26, 24, pricon if "pull" in label else repoicon, ink, 1.1)
    art += text(60, 40, label, 16, 600, "#ebf6ff", -.2)
    x = 241
    art += f'<rect x="{x}" y="23" width="48" height="23" rx="11.5" fill="{ink}" opacity=".15"/>'
    art += text(x+24, 39, f"{count:,}", 13.5, 650, ink, align="middle")
    art += text(1030, 39, hint, 14, 550, ink, align="end")
    art += '</g><rect x="6.5" y="9.5" width="1043" height="50" rx="11.5" fill="none" stroke="#a8d6ff" stroke-opacity=".17"/>'
    return svg(f"{label} · {count:,} · {hint}", art, 1056, 66)


def panel_heading(col, label, metric):
    art = f'''<defs><linearGradient id="t"><stop stop-color="{PANELS[col]}"/><stop offset="1" stop-color="{TINTS[col]}"/></linearGradient></defs>
    <path fill="url(#t)" d="M0 46V14Q0 0 14 0H326Q340 0 340 14V46Z"/>'''
    art += text(16, 29, label, 15.6, 650)
    size = min(12.1, 515 / len(metric)) if label == "PRs" else 12.1
    art += text(324, 28, metric, size, 600, ACCENTS[col], align="end")
    return svg(f"{label} · {metric}", art, 340, 46)


def activity_row(name, count, subtitle, accent, symbol):
    art = f'<rect width="340" height="72" fill="{PANELS[0]}"/><path stroke="#292942" d="M15 0h310"/>'
    art += line(15, 17, symbol, accent, .86)
    art += text(43, 30, crop(name, 30), 13.7, 600)
    art += text(324, 30, str(count), 14.3, 650, accent, align="end")
    art += text(43, 51, subtitle, 12, 440, "#aeb2cb")
    art += line(314, 42, "M0 10 10 0M1 0h9v9", "#9b9fbe", .87, 1.35)
    return svg(f"{name} · {subtitle} · {count}", art, 340, 72)


def panel_note(col, line1, line2, bar=""):
    art = f'<rect width="340" height="66" fill="{PANELS[col]}"/><path stroke="#ffffff" stroke-opacity=".09" d="M15 0h310"/>'
    art += text(16, 23 if bar else 27, line1, 13.2, 600, ACCENTS[col])
    art += text(16, 42 if bar else 47, line2, 12, 440, "#bcc5db")
    return svg(line1+" · "+line2, art+bar, 340, 66)


def foot(col, caption, langs=None):
    art = f'<path fill="{TINTS[col]}" d="M0 0H340V33Q340 47 326 47H14Q0 47 0 33Z"/>'
    art += text(16, 29, caption, 13.4, 600)
    art += line(312, 18, "M0 10 10 0M1 0h9v9", ACCENTS[col], 1, 1.55)
    if langs:
        colors = {"Go":"#50d1ed", "TypeScript":"#69b6ff", "Python":"#ffdc67", "Rust":"#ffac91"}
        used = [name for name in colors if name in langs]
        for i, name in enumerate(used):
            size = .99 if name == "Go" else .64
            x = 282 - 26*(len(used)-1-i)
            art += f'<path d="{BRANDS[name]}" transform="translate({x} 24) scale({size}) translate(-12 -12)" fill="{colors[name]}"/>'
        caption += " · Changed files · " + ", ".join(sorted(langs))
    return svg(caption,art,340,47)


def render(sid, day, gh, stats, steam, items):
    assets = {}

    def image(name, source, url=None, width=32):
        title = escape(ET.fromstring(source)[0].text)
        assets[name + ".svg"] = source
        tag = f'<img src="./profile/cards/{name}.svg" width="{width}%" align="middle" alt="{title}">'
        if url:
            return f'<a href="{escape(url)}" title="{title}">{tag}</a>'
        return f'<a id="daily-{name}">{tag}</a>'

    def tile(name, source, url, column, band=72, wide=False):
        # Each inline PNG/JPEG is already embedded in its own SVG by steam_row().
        h = band
        w = 528 if wide else 352
        inner = w - 12
        art = ""
        if band in (66, 72):
            art += f'<rect x="6" width="{inner}" height="{h}" fill="{PANELS[column]}"/>'
        if source:
            art += embedded(source, name, 6, 0, inner, h)
        title = ET.fromstring(source)[0].text if source else " "
        width = 46.5 if wide else 31
        if isinstance(url, tuple):
            # GitHub renders each SVG as one image. Two adjacent crops give the PR
            # and its upstream commit independent links within the same column.
            left = 3 * w // 4
            commit = f'<g transform="translate(-{left} 0)">{art}</g>'
            return (image(name, svg(title, art, left, h), url[0], width * .75)
                    + image(name + "-commit", svg("Upstream commit · " + title, commit, w-left, h),
                            url[1], width * .25))
        return image(name, svg(title, art, w, h), url, width)

    def row(entries):
        # One em mirrors the native disclosure marker. No inter-image whitespace.
        return '<div align="center">&emsp;'+''.join(entries)+'</div>'

    def summary(key, source):
        return '<div align="center"><details><summary>'+image(key,source,width=93)+'</summary>'

    prs = gh["prs"]
    author = f"author:{USER} is:public"
    external = author + f" -user:{USER}"
    joined = datetime.fromisoformat(gh["created_at"].replace("Z", "+00:00")).strftime("%b %Y")
    merged = {pr["repo"].split("/")[-1] for pr in prs if pr["state"] == "merged"}
    sole = next(iter(merged), "")
    label = sole+" stars" if stats["merged_projects"]==1 and len(sole)<=7 else "Repo stars"
    sub = ("PR" if len(prs)==1 else "PRs")+" across "+count_text(stats["projects"],"project")
    pr_metric = f"{stats['merged']} merged · {stats['open']} open"
    note_text = "Each project with a merged PR counts once."
    if stats["adopted"]:
        label = "Repo stars"
        sub = ("PR" if len(prs)==1 else "PRs") + " · " + count_text(stats["projects"], "project")
        sub += f" · {stats['adopted']:,} adopted"
        pr_metric = f"{stats['merged']:,} merged · {stats['adopted']:,} adopted · {stats['open']:,} open"
        note_text = "Each repo with a merged or adopted PR counts once."
    cards = [
        make_card("github", "GitHub", "#141426", "#d1afff", clean(gh.get("display_name") or "") or USER, f"Member since {joined}", [
            (ICONS["Commits"], f"{gh['commits']:,}", "Commits"),
            (repoicon,stats["repos"],"Repo" if stats["repos"]==1 else "Repos"),
            (ICONS["Stars"], f"{stats['stars']:,}", "Stars")]),
        make_card("prs", "External PRs", "#211826", "#ffd18b", f"{len(prs):,}", sub, [
            (ICONS["Merged"],stats["merged"],"Merged"),(pricon,stats["open"],"Open"),
            (ICONS["Stars"],f"{stats['accepted_project_stars']:,}",label)]),
        make_card("workshop", "Steam Workshop", "#0c182b", "#83daff", f"{steam['active']:,}", "Active subscriptions", [
            (ICONS["Lifetime subs"],f"{steam['lifetime']:,}","Lifetime subs"),
            (ICONS["Favorites"],f"{steam['favorites']:,}","Favorites"),
            (ICONS["Views"],f"{steam['views']:,}","Views")])]
    cover = ''.join(embedded(card, f"hero{i}", 6+352*i, 0, 340, 240) for i,card in enumerate(cards))
    alt = " · ".join(ET.fromstring(card)[0].text for card in cards)
    html = [summary("overview",svg(alt,cover,1056,250))]
    commits = sorted(gh["by_repo"].items(), key=lambda kv:(-kv[1],kv[0]))
    repos = sorted(gh["repos"].items(), key=lambda kv:(-kv[1],kv[0]))
    palette = ["#bf9cff","#7bcfff","#75dabe","#ffcf8a","#ff91b1"]
    personal, projects, workshop_rows = [], [], []
    chart = ""
    x = 16
    for i,(name,n) in enumerate(commits):
        color = palette[i%len(palette)]
        personal.append((f"commit-{i+1}", activity_row(name,f"{n:,}","Public commits",
                         color,ICONS["Commits"]), search_link(f"author:{USER} repo:{name}", "commits")))
        length = 308*n/max(1,gh["commits"])
        chart += f'<rect x="{x:.2f}" y="52" width="{length:.2f}" height="4" fill="{color}"/>'
        x += length
    owned = [(f"repo-{i+1}",activity_row(name, f"☆ {n:,}", "Personal repository", ACCENTS[0], repoicon),
              "https://github.com/"+name) for i,(name,n) in enumerate(repos)]
    issue = ("issues", activity_row("Issues opened",f"{stats['issues']:,}", "In other repositories",
            "#b9adff",ICONS["Issues"]), search_link(external+" is:issue","issues"))
    lead = personal[:3] + owned[:1]
    extra_personal = personal[3:] + owned[1:]
    take = 4-len(lead)
    personal = lead + extra_personal[:take] + [issue]
    extra_personal = extra_personal[take:]
    review = None
    ranks = dict.fromkeys(("merged", "adopted", "open", "closed"), 0)
    for statuses in (("merged", "adopted"), ("open",), ("closed",)):
        group = sorted((pr for pr in prs if pull_status(pr) in statuses),
                       key=lambda pr:(-pr["stars"],pr["repo"],-pr["number"]))
        if "adopted" in statuses and stats["adopted"]:
            first = next(i for i, pr in enumerate(group) if pull_status(pr) == "adopted")
            if first >= 5:
                group.insert(4, group.pop(first))
        for i,pr in enumerate(group):
            status = pull_status(pr)
            ranks[status] += 1
            url = pr["url"]
            if status == "adopted":
                url = (url, f"https://github.com/{pr['repo']}/commit/{pr['adopted_sha']}")
            projects.append((f"{status}-{ranks[status]}",pull_row(pr,i,len(group)),url))
            if (status=="merged" and pr.get("review") and pr["repo"]=="Syngnat/GoNavi" and pr["number"]==1802):
                review = ("review",APPROVAL,pr["url"]+"#pullrequestreview-6542688443")
    ordered = sorted(items.items(),key=lambda kv:(-kv[1]["active"],kv[0]))
    for i,(fid,item) in enumerate(ordered):
        workshop_rows.append((f"item-{i+1}",steam_row(i,item,ordered[0][1]["active"]),ITEM+fid))
    details = [("Public activity",count_text(gh["commits"],"commit")),
               ("Pull requests" if len(pr_metric) <= 31 else "PRs", pr_metric),
               ("Most subscribed",f"Top 5 of {len(items)}" if len(items)>5 else count_text(len(items),"item"))]
    html.append(row([tile(key,panel_heading(i,*details[i]),None,i,46)
                     for i,key in enumerate(("activity","pulls","rank"))]))
    columns = (personal,projects,workshop_rows)
    for i in range(min(5,max(map(len,columns)))):
        html.append(row([tile(*(col[i] if i<len(col) else (f"empty-{j}-{i}",None,None)),j)
                         for j,col in enumerate(columns)]))
    note = panel_note(0, "Commits by repository", "Public default branches", chart)
    if not review:
        review = ("pr-note",panel_note(1,f"{stats['accepted_project_stars']:,} project stars", note_text),None)
    top = sum(it["active"] for _,it in ordered[:5])
    share = top/max(steam["active"],1)
    bar = '<rect x="16" y="52" width="308" height="4" rx="2" fill="#21334b"/>'
    bar += f'<rect x="16" y="52" width="{share*308:.2f}" height="4" rx="2" fill="#72cdf9"/>'
    catalogue = panel_note(2, f"Top {min(5,len(items))} share · {share:.1%}",
                           f"{top:,} of {steam['active']:,} active subscriptions", bar)
    html.append(row([tile("scope",note,search_link(author,"commits"),0,66),
                     tile(*review,1,66),tile("share",catalogue,None,2,66)]))
    used = {lang for pr in prs for lang in pr["languages"]}
    html.append(row([tile("profile",foot(0,"Open GitHub profile"),"https://github.com/"+USER,0,47),
                     tile("all-prs",foot(1,"All pull requests",used),search_link(external+" is:pr","pullrequests"),1,47),
                     tile("workshop-link",foot(2,"Open Steam Workshop"),WORKSHOP.format(sid),2,47)]))

    def gallery(key, title, hint, entries, col):
        if not entries:
            return
        html.append(summary(key,collection_bar(title,len(entries),hint)))
        for i in range(0,len(entries),2):
            pair = entries[i:i+2]
            html.append(row([tile(*entry,col,107,True) for entry in pair]))
        html.append("</details></div>")

    if len(workshop_rows) > 5:
        button = image("more-items",workshop_toggle(len(workshop_rows)-5),width=31)
        html.append('<div align="right"><details><summary>'+button+'</summary>')
        # Leave the GitHub and PR slots empty without extending the item link into them.
        assets["inset.svg"] = svg(" ", "", 704, 1)
        for index, entry in enumerate(workshop_rows[5:],6):
            inset = (f'<a id="daily-inset-{index}"><img src="./profile/cards/inset.svg" '
                     'width="62%" height="1" align="middle" alt=""></a>')
            html.append(row([inset,tile(*entry,2)]))
        html.append("</details></div>")
    gallery("more-prs","More pull requests",count_text(len(projects),"PR")+" in total",projects[5:],1)
    gallery("more-repos","More GitHub activity","Public repositories",extra_personal,0)
    html += ["</details></div>", "",
             f'<sub>Updated {day} (UTC+8) · '
             '<a href="./profile/history.json">History</a></sub>']
    return "\n".join(html), assets


def replace_section(readme, body):
    block = BEGIN + "\n" + body + "\n" + END
    if BEGIN in readme or END in readme:
        if readme.count(BEGIN) != 1 or readme.count(END) != 1 or readme.index(BEGIN) >= readme.index(END):
            raise Problem("README 自动更新标记损坏，请检查 profile:daily:start / end")
        return readme.split(BEGIN)[0] + block + readme.split(END)[1]
    if OLD in readme.splitlines():
        return readme.replace(OLD, "\n" + block + "\n", 1)
    return readme.rstrip() + "\n\n" + block + "\n"


def run():
    sid = os.getenv("STEAM_ID", "").strip()
    if not re.fullmatch(r"7656[0-9]{13}", sid):
        raise Problem("请把 STEAM_ID 设为 17 位个人 SteamID64，不能填主页链接")
    today = datetime.now(timezone(timedelta(hours=8))).date().isoformat()
    path = Path("README.md")
    readme = path.read_text(encoding="utf-8")
    history = OUT / "history.json"
    hist = json.loads(history.read_text(encoding="utf-8")) if history.exists() else {}
    if not isinstance(hist, dict):
        raise Problem("历史文件格式不正确")
    gh = github()
    stats = totals(gh)
    steam, items = workshop(sid)
    icon_count = add_game_icons(items)
    hist[today] = {"github": stats, "steam": steam}
    body, assets = render(sid, today, gh, stats, steam, items)
    updated = replace_section(readme, body)
    publish = os.getenv("PUBLISH", "false").lower() == "true"
    mode = "准备发布，请确认最后的推送步骤成功" if publish else "仅预览，本次不会改动主页"
    summary = f"""## {mode}

{today} (UTC+8) · 本次生成 {len(assets)} 个 SVG 文件，已获取 {icon_count}/{steam['games']} 款游戏的 Steam 图标

| 卡片 | 公开统计 |
| --- | --- |
| GitHub | {stats['commits']} 次提交，{stats['repos']} 个非 Fork 仓库，{stats['stars']:,} Stars，{stats['issues']} 条外部 Issue |
| External PRs | {stats['prs']} 条，{stats['merged']} 已合并，{stats['open']} 开放，{stats['closed']} 关闭未合并（其中 {stats['adopted']} 个补丁已采纳） |
| 项目 Stars | {stats['accepted_projects']} 个合并 PR 或采纳补丁的项目，去重后合计 {stats['accepted_project_stars']:,} Stars |
| Steam Workshop | {len(items)} 件公开作品，{steam['games']} 款游戏，{steam['active']:,} 当前订阅 |
| Steam 累计 | {steam['lifetime']:,} 历史订阅，{steam['favorites']:,} 收藏，{steam['views']:,} 浏览 |

首次发布会替换识别到的旧统计卡。后续只更新 README 自动标记之间的内容与统计文件。
"""
    if os.getenv("GITHUB_STEP_SUMMARY"):
        with open(os.environ["GITHUB_STEP_SUMMARY"], "a", encoding="utf-8") as out:
            out.write(summary)
    print(summary)
    if not publish:
        return

    # Only the next workflow step commits successful builds. Never push partial data.
    cards = OUT / "cards"
    cards.mkdir(exist_ok=True, parents=True)
    for name, source in assets.items():
        (cards / name).write_text(source, encoding="utf-8")
    for old in cards.glob("*.svg"):
        if old.name not in assets and re.fullmatch(
                r"(?:(?:merged|open|closed|repo|commit|item|pr)-[0-9]+|merged|open|closed|"
                r"adopted-[0-9]+(?:-commit)?|review|languages|distribution|show-all|pr-note|more-(?:commits|repos|prs|items)|"
                r"empty-[0-2]-[0-4]|inset|github|prs|workshop|commits|scope|repos|activity|profile|rank|star-scope|all-prs|workshop-link|blank)\.svg", old.name):
            old.unlink()
    history.write_text(json.dumps(hist, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    path.write_text(updated, encoding="utf-8")


if __name__ == "__main__":
    try:
        run()
    except Problem as err:
        sys.exit(f"统计停止：{err}。未推送任何更改。")
    except (KeyError, ValueError, TypeError, AttributeError, OSError):
        sys.exit("统计停止：响应字段、历史文件或文件路径不符合预期。未推送任何更改。")
