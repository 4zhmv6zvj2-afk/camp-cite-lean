#!/usr/bin/env python3
"""Style-specific record adapters for scripts/run_cross_style_bank.py."""

from __future__ import annotations

_SHARED_KEYS = (
    "creators",
    "editors",
    "date",
    "title",
    "translatedTitle",
    "containerTitle",
    "edition",
    "volume",
    "issue",
    "locator",
    "publisher",
    "publisherPlace",
    "jurisdiction",
    "doi",
    "url",
    "accessedDate",
    "inTextOnly",
)
_CTR_KEYS = (
    "series",
    "identifier",
    "translator",
    "originalLanguage",
    "narrator",
    "illustrator",
    "reprintNote",
    "formatTag",
    "medium",
    "recipient",
    "description",
    "venue",
    "eventDate",
    "collectionName",
)
_APA_AU_KEYS = (
    "translators",
    "otherContributors",
    "hasEtAl",
    "titlePreserveCase",
    "shortTitle",
    "containerPreserveCase",
    "supplement",
    "articleNumber",
    "institution",
    "archive",
    "archiveId",
    "reportNumber",
    "version",
    "genre",
    "descriptors",
    "handle",
    "partLabel",
    "conferenceName",
    "conferenceLocation",
    "legalCitation",
    "court",
    "arxivId",
    "isDynamicWeb",
    "secondaryOnly",
)
_CTR_FALLBACKS = (
    ("description", "genre"),
    ("collectionName", "archive"),
    ("venue", "conferenceLocation"),
    ("publisher", "institution"),
)
_IEEE_KEYS = (
    "translators",
    "hasEtAl",
    "conferenceDate",
    "pubStatus",
    "titlePreserveCase",
    "shortTitle",
    "originalLanguage",
    "series",
    "partLabel",
    "chapterNumber",
    "sectionNumber",
    "articleNumber",
    "institution",
    "department",
    "conferenceName",
    "conferenceLocation",
    "reportNumber",
    "paperNumber",
    "patentNumber",
    "standardNumber",
    "version",
    "repository",
    "medium",
    "genre",
    "courseCode",
    "semester",
    "arxivId",
    "legalCitation",
    "court",
    "note",
    "useDoiUrl",
)
_VANCOUVER_KEYS = (
    "translators",
    "hasEtAl",
    "updatedDate",
    "titlePreserveCase",
    "originalLanguage",
    "series",
    "partLabel",
    "supplement",
    "articleNumber",
    "institution",
    "eventName",
    "eventLocation",
    "reportNumber",
    "patentNumber",
    "patentCountry",
    "degreeType",
    "medium",
    "version",
    "repository",
    "legalCitation",
    "sectionColumn",
    "scale",
    "extent",
    "pmid",
    "pmcid",
    "note",
)
_MLA9_KEYS = (
    "translators",
    "otherContributors",
    "hasEtAl",
    "titlePreserveCase",
    "shortTitle",
    "isTitleDescription",
    "isStandalone",
    "containerPreserveCase",
    "version",
    "number",
    "originalDate",
    "location",
    "genre",
    "institution",
    "handle",
    "secondContainer",
    "secondaryOnly",
)
_CHICAGO18_KEYS = (
    "translators",
    "hasEtAl",
    "originalDate",
    "titlePreserveCase",
    "shortTitle",
    "reviewedWorkTitle",
    "reviewedAuthor",
    "series",
    "totalVolumes",
    "chapterNumber",
    "institution",
    "conferenceName",
    "conferenceLocation",
    "conferenceDate",
    "reportNumber",
    "version",
    "genre",
    "medium",
    "handle",
    "platform",
    "legalCitation",
    "court",
    "originalSource",
    "note",
)
_STYLE_EXTRA = {
    "apa7": (
        "originalDate",
        "originalTitle",
        "volumeTitle",
        "volumeTitlePreserveCase",
        "collectionTitle",
        "isOngoing",
    ),
    "harvard_au": ("conferenceDate",),
}


def adapt_record(
    source: dict[str, object],
    card_id: str,
    style: str,
    section: str,
    overrides: dict[str, object] | None = None,
) -> dict[str, object]:
    merged = {**source, **(overrides or {})}
    rec: dict[str, object] = {
        "id": card_id,
        "section": section,
        **{k: merged[k] for k in _SHARED_KEYS if k in merged},
    }
    if style == "harvard_ctr":
        rec.update({k: merged[k] for k in _CTR_KEYS if k in merged})
        alt = next(
            (merged[k] for k in ("partLabel", "reportNumber", "legalCitation", "archiveId") if k in merged),
            None,
        )
        if "identifier" not in rec and alt is not None:
            rec["identifier"] = alt
        for dst, src in _CTR_FALLBACKS:
            if dst not in rec and src in merged:
                rec[dst] = merged[src]
        if "edition" not in rec and "version" in merged:
            ver = str(merged["version"])
            rec["edition"] = f"Version {ver}" if ver[:1].isdigit() else merged["version"]
        if "editors" not in rec and section == "G22.3a" and isinstance(merged.get("otherContributors"), list):
            rec["editors"] = [{**c, "role": "editor"} for c in merged["otherContributors"] if isinstance(c, dict)]
        if "containerTitle" in rec and section == "G33.3a":
            rec.setdefault("description", rec.pop("containerTitle"))
        if "creators" not in rec and "publisher" in rec and section == "G24.2":
            rec["creators"] = [{"kind": "organisation", "name": rec["publisher"]}]
        if "formatTag" not in rec and section == "G2.2":
            rec["formatTag"] = "preprint"
        return rec
    if style == "ieee":
        rec.pop("inTextOnly", None)
        rec.update({k: merged[k] for k in _IEEE_KEYS if k in merged})
        if "repository" not in rec and "archive" in merged:
            rec["repository"] = merged["archive"]
        if "containerTitle" not in rec and "medium" in merged and section == "II.T_social":
            rec["containerTitle"] = merged["medium"]
        if "standardNumber" not in rec and section == "II.P" and "partLabel" in merged:
            rec["standardNumber"] = merged["partLabel"]
        return rec
    if style == "vancouver":
        rec.pop("inTextOnly", None)
        rec.pop("jurisdiction", None)
        rec.update({k: merged[k] for k in _VANCOUVER_KEYS if k in merged})
        if isinstance(merged.get("eventDate"), dict):
            rec["eventDate"] = merged["eventDate"]
        if "repository" not in rec and "archive" in merged:
            rec["repository"] = merged["archive"]
        if "eventLocation" not in rec:
            for src in ("conferenceLocation", "venue"):
                if src in merged:
                    rec["eventLocation"] = merged[src]
                    break
        if "degreeType" not in rec and section == "CM05" and "genre" in merged:
            rec["degreeType"] = merged["genre"]
        if "reportNumber" not in rec and section == "CM04" and "partLabel" in merged:
            rec["reportNumber"] = merged["partLabel"]
        if "creators" not in rec and isinstance(merged.get("otherContributors"), list):
            rec["creators"] = merged["otherContributors"]
        if "medium" not in rec and section == "CM15":
            rec["medium"] = "motion picture"
        if "containerTitle" not in rec and "medium" in rec and section == "CM26_blog":
            rec["containerTitle"] = rec.pop("medium")
        return rec
    if style == "mla9":
        rec.pop("translatedTitle", None)
        rec.pop("jurisdiction", None)
        edition_val = rec.pop("edition", None)
        rec.update({k: merged[k] for k in _MLA9_KEYS if k in merged})
        if "version" not in rec and isinstance(edition_val, str) and edition_val:
            rec["version"] = edition_val.replace("edn.", "ed.")
        if "number" not in rec:
            for src in ("partLabel", "reportNumber", "legalCitation", "archiveId"):
                if src in merged:
                    rec["number"] = merged[src]
                    break
        if "containerTitle" not in rec:
            if "medium" in merged and section == "5.100_social":
                rec["containerTitle"] = merged["medium"]
            elif "archive" in merged:
                rec["containerTitle"] = merged["archive"]
        if "publisher" not in rec and "court" in merged and section == "5.100_gov_legal":
            rec["publisher"] = merged["court"]
        if isinstance(rec.get("otherContributors"), list):
            rec["otherContributors"] = [
                {**c, "role": {"custom": "directed"}}
                if isinstance(c, dict) and c.get("role") == {"custom": "director"}
                else c
                for c in rec["otherContributors"]
            ]
        if section == "mla_ai":
            creators_list = rec.pop("creators", None)
            if "publisher" not in rec and isinstance(creators_list, list) and creators_list:
                first_c = creators_list[0]
                if isinstance(first_c, dict) and isinstance(first_c.get("name"), str):
                    rec["publisher"] = first_c["name"]
        if "version" in rec and isinstance(rec["version"], str):
            ver = rec["version"]
            if ver[:1].isdigit() and "ed." not in ver:
                rec["version"] = f"version {ver}"
        return rec
    if style in ("chicago_nb", "chicago_ad"):
        rec.pop("translatedTitle", None)
        rec.pop("inTextOnly", None)
        rec.update({k: merged[k] for k in _CHICAGO18_KEYS if k in merged})
        if "platform" not in rec and section == "ch14_social" and "medium" in rec:
            rec["platform"] = rec.pop("medium")
        if "creators" not in rec and isinstance(merged.get("otherContributors"), list):
            rec["creators"] = merged["otherContributors"]
        if "conferenceName" not in rec and section == "ch14_conference_paper" and "containerTitle" in merged:
            rec["conferenceName"] = merged["containerTitle"]
        if "conferenceLocation" not in rec and "venue" in merged:
            rec["conferenceLocation"] = merged["venue"]
        if "conferenceDate" not in rec and isinstance(merged.get("eventDate"), dict):
            rec["conferenceDate"] = merged["eventDate"]
        if "reportNumber" not in rec and section == "ch14_report" and "partLabel" in merged:
            rec["reportNumber"] = merged["partLabel"]
        if "publisher" not in rec and "archive" in merged and section == "ch14_report":
            rec["publisher"] = merged["archive"]
        if section == "ch14_generative_ai" and "containerTitle" in rec and "publisher" not in rec:
            tool_name = rec.pop("containerTitle")
            old_creators = rec.get("creators")
            if isinstance(old_creators, list) and old_creators and isinstance(old_creators[0], dict):
                if isinstance(old_creators[0].get("name"), str):
                    rec["publisher"] = old_creators[0]["name"]
            if isinstance(tool_name, str) and tool_name:
                rec["creators"] = [{"kind": "organisation", "name": tool_name}]
        return rec
    rec.update({k: merged[k] for k in (*_APA_AU_KEYS, *_STYLE_EXTRA[style]) if k in merged})
    if "containerTitle" not in rec and "medium" in merged:
        rec["containerTitle"] = merged["medium"]
    if "version" not in rec and style == "apa7" and "edition" in merged and section.startswith("10.10_"):
        rec["version"] = str(merged["edition"]).removeprefix("Version ").strip()
    return rec
