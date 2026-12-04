#!/usr/bin/env python3
"""Fetch objective post-ASC-606 SEC EDGAR XBRL observable-M SaaS/Cloud panel (V5).

Includes BOTH active issuers and historically acquired / taken-private /
distressed US-GAAP software/cloud/subscription issuers resolved via explicit
SEC CIKs so attrition and post-Nov-2022 exits are directly represented.

Outputs:
  - business-gravity-field/paper/data/sec_saas_panel_v5.csv
  - business-gravity-field/paper/data/sec_saas_universe_v5.json
  - business-gravity-field/paper/data/DATA_PROVENANCE_V5.md
"""

from __future__ import annotations

import csv
import datetime
import json
import os
import ssl
import statistics
import time
import urllib.request
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

USER_AGENT = "QingyuanShan ManiphysResearch/1.0 (shanqingyuan@manifold-s.com)"
HERE = Path(__file__).resolve().parent
CACHE_DIR = Path("/tmp/sec_cache_v5")
OUT_CSV = HERE / "sec_saas_panel_v5.csv"
OUT_META = HERE / "sec_saas_universe_v5.json"
OUT_MD = HERE / "DATA_PROVENANCE_V5.md"

START_DATE = "2018-01-01"
END_DATE = "2026-11-30"

# Pre-specified candidate universe (Active + Acquired/Taken-Private/Distressed US-GAAP SaaS & Cloud Platforms)
# Pre-2022 10-K functional exposure coding `product_exp`:
#   +1: Point Content / EdTech / Helpdesk / Doc-Sign / Team-Work / Comms Tools exposed to GenAI substitution
#    0: Core Enterprise ERP / Vertical / Engineering / Financial / Transactional Systems of Record
#   -1: AI-Complement Cybersecurity, Observability, Cloud Data/Runtime Infrastructure & Identity
UNIVERSE: List[Dict[str, Any]] = [
    # --- Active +1 (Exposed Workflow / Content / EdTech / Comms / Marketing Tools) ---
    {"ticker": "CHGG", "product_exp": 1, "sector": "EdTech_Study", "exit_status": "distressed"},
    {"ticker": "COUR", "product_exp": 1, "sector": "EdTech_Courses", "exit_status": "active"},
    {"ticker": "UDMY", "cik": "0001607939", "product_exp": 1, "sector": "EdTech_Courses", "exit_status": "active"},
    {"ticker": "DUOL", "product_exp": 1, "sector": "EdTech_Language", "exit_status": "active"},
    {"ticker": "DOCU", "product_exp": 1, "sector": "Agreement_Doc_Workflow", "exit_status": "active"},
    {"ticker": "ZM",   "product_exp": 1, "sector": "Comms_Collab", "exit_status": "active"},
    {"ticker": "DBX",  "product_exp": 1, "sector": "Content_Sync", "exit_status": "active"},
    {"ticker": "BOX",  "product_exp": 1, "sector": "Content_Mgmt", "exit_status": "active"},
    {"ticker": "RNG",  "product_exp": 1, "sector": "Comms_UCaaS", "exit_status": "active"},
    {"ticker": "FIVN", "product_exp": 1, "sector": "ContactCenter_AI", "exit_status": "active"},
    {"ticker": "ASAN", "product_exp": 1, "sector": "Work_Mgmt", "exit_status": "active"},
    {"ticker": "MNDY", "product_exp": 1, "sector": "Work_Mgmt", "exit_status": "active"},
    {"ticker": "FRSH", "product_exp": 1, "sector": "Support_CRM", "exit_status": "active"},
    {"ticker": "HUBS", "product_exp": 1, "sector": "Marketing_CRM", "exit_status": "active"},
    {"ticker": "ADBE", "product_exp": 1, "sector": "Creative_Doc_Cloud", "exit_status": "active"},
    {"ticker": "YEXT", "product_exp": 1, "sector": "Search_Content", "exit_status": "distressed"},
    {"ticker": "DOMO", "cik": "0001505952", "product_exp": 1, "sector": "BI_Dashboards", "exit_status": "active"},
    {"ticker": "SEMR", "cik": "0001831840", "product_exp": 1, "sector": "SEO_Marketing", "exit_status": "active"},
    {"ticker": "BRZE", "product_exp": 1, "sector": "Customer_Engagement", "exit_status": "active"},
    {"ticker": "PATH", "product_exp": 1, "sector": "RPA_Automation", "exit_status": "active"},
    {"ticker": "VERI", "product_exp": 1, "sector": "Applied_AI_Media", "exit_status": "distressed"},
    {"ticker": "TEAM", "product_exp": 1, "sector": "Dev_Collab", "exit_status": "active"},
    {"ticker": "KVYO", "product_exp": 1, "sector": "Marketing_Auto", "exit_status": "active"},
    {"ticker": "GDDY", "product_exp": 1, "sector": "Web_Presence_SMB", "exit_status": "active"},
    {"ticker": "BILL", "product_exp": 1, "sector": "SMB_AP_AR", "exit_status": "active"},
    # --- Acquired / Taken-Private +1 ---
    {"ticker": "ZEN",  "cik": "0001463172", "product_exp": 1, "sector": "Support_Helpdesk", "exit_status": "acquired_private"},
    {"ticker": "SMAR", "cik": "0001366561", "product_exp": 1, "sector": "Work_Mgmt", "exit_status": "acquired_private"},
    {"ticker": "SQSP", "cik": "0001496963", "product_exp": 1, "sector": "Web_Builder", "exit_status": "acquired_private"},
    {"ticker": "WORK", "cik": "0001764925", "product_exp": 1, "sector": "Comms_Collab", "exit_status": "acquired_strategic"},
    # --- Active 0 (Systems of Record / ERP / Vertical & Engineering SaaS) ---
    {"ticker": "CRM",  "product_exp": 0, "sector": "Enterprise_CRM_SOR", "exit_status": "active"},
    {"ticker": "NOW",  "product_exp": 0, "sector": "ITSM_Workflow_SOR", "exit_status": "active"},
    {"ticker": "WDAY", "product_exp": 0, "sector": "HCM_Fin_ERP", "exit_status": "active"},
    {"ticker": "INTU", "product_exp": 0, "sector": "Tax_Accounting_SOR", "exit_status": "active"},
    {"ticker": "VEEV", "product_exp": 0, "sector": "LifeSci_Vertical_SaaS", "exit_status": "active"},
    {"ticker": "PTC",  "product_exp": 0, "sector": "PLM_CAD_SOR", "exit_status": "active"},
    {"ticker": "CDNS", "product_exp": 0, "sector": "EDA_Design_SOR", "exit_status": "active"},
    {"ticker": "SNPS", "product_exp": 0, "sector": "EDA_Design_SOR", "exit_status": "active"},
    {"ticker": "ADSK", "product_exp": 0, "sector": "AEC_CAD_SOR", "exit_status": "active"},
    {"ticker": "PAYC", "product_exp": 0, "sector": "HCM_Payroll_SOR", "exit_status": "active"},
    {"ticker": "PCTY", "product_exp": 0, "sector": "HCM_Payroll_SOR", "exit_status": "active"},
    {"ticker": "DAY",  "cik": "0001725057", "product_exp": 0, "sector": "HCM_Payroll_SOR", "exit_status": "active"},
    {"ticker": "APPF", "product_exp": 0, "sector": "RealEstate_Vertical_SaaS", "exit_status": "active"},
    {"ticker": "ROP",  "product_exp": 0, "sector": "Vertical_Software_SOR", "exit_status": "active"},
    {"ticker": "TYL",  "product_exp": 0, "sector": "GovTech_Vertical_SOR", "exit_status": "active"},
    {"ticker": "GWRE", "product_exp": 0, "sector": "Insurance_Vertical_SOR", "exit_status": "active"},
    {"ticker": "BSY",  "product_exp": 0, "sector": "Infra_Engineering_SOR", "exit_status": "active"},
    {"ticker": "WK",   "product_exp": 0, "sector": "FinReporting_SOR", "exit_status": "active"},
    {"ticker": "NCNO", "product_exp": 0, "sector": "Banking_Vertical_SOR", "exit_status": "active"},
    {"ticker": "BLKB", "product_exp": 0, "sector": "Nonprofit_Vertical_SOR", "exit_status": "active"},
    {"ticker": "QTWO", "product_exp": 0, "sector": "Banking_Vertical_SOR", "exit_status": "active"},
    {"ticker": "PCOR", "product_exp": 0, "sector": "Construction_Vertical_SOR", "exit_status": "active"},
    {"ticker": "APPN", "product_exp": 0, "sector": "LowCode_BPM", "exit_status": "active"},
    {"ticker": "PEGA", "product_exp": 0, "sector": "Enterprise_Decision_CRM", "exit_status": "active"},
    {"ticker": "ORCL", "product_exp": 0, "sector": "Database_ERP_SOR", "exit_status": "active"},
    {"ticker": "SHOP", "product_exp": 0, "sector": "Commerce_OS", "exit_status": "active"},
    {"ticker": "TOST", "product_exp": 0, "sector": "Restaurant_POS_SOR", "exit_status": "active"},
    {"ticker": "TTD",  "product_exp": 0, "sector": "AdTech_DSP", "exit_status": "active"},
    {"ticker": "ZUO",  "product_exp": 0, "sector": "Billing_SOR", "exit_status": "acquired_private"},
    # --- Acquired / Taken-Private 0 ---
    {"ticker": "ANSS", "cik": "0001013462", "product_exp": 0, "sector": "Physics_Sim_SOR", "exit_status": "acquired_strategic"},
    {"ticker": "COUP", "cik": "0001385867", "product_exp": 0, "sector": "Spend_Mgmt_SOR", "exit_status": "acquired_private"},
    {"ticker": "PLAN", "cik": "0001540755", "product_exp": 0, "sector": "Enterprise_Planning_SOR", "exit_status": "acquired_private"},
    {"ticker": "AVLR", "cik": "0001348036", "product_exp": 0, "sector": "Tax_Compliance_SOR", "exit_status": "acquired_private"},
    {"ticker": "CTXS", "cik": "0000877890", "product_exp": 0, "sector": "Enterprise_Workspace", "exit_status": "acquired_private"},
    {"ticker": "ALTR", "cik": "0001701732", "product_exp": 0, "sector": "Sim_Analytics_SOR", "exit_status": "acquired_strategic"},
    {"ticker": "CSOD", "cik": "0001401680", "product_exp": 0, "sector": "Talent_LMS_SOR", "exit_status": "acquired_private"},
    # --- Active -1 (AI-Complement Security, Observability, Data/Runtime Infra, Identity) ---
    {"ticker": "CRWD", "product_exp": -1, "sector": "Cybersecurity", "exit_status": "active"},
    {"ticker": "PANW", "product_exp": -1, "sector": "Cybersecurity", "exit_status": "active"},
    {"ticker": "FTNT", "product_exp": -1, "sector": "Cybersecurity", "exit_status": "active"},
    {"ticker": "ZS",   "product_exp": -1, "sector": "ZeroTrust_Sec", "exit_status": "active"},
    {"ticker": "OKTA", "product_exp": -1, "sector": "Identity_Auth", "exit_status": "active"},
    {"ticker": "NET",  "product_exp": -1, "sector": "Edge_Cloud_Security", "exit_status": "active"},
    {"ticker": "DDOG", "product_exp": -1, "sector": "Observability_Infra", "exit_status": "active"},
    {"ticker": "MDB",  "product_exp": -1, "sector": "Database_Infra", "exit_status": "active"},
    {"ticker": "ESTC", "product_exp": -1, "sector": "Search_Data_Infra", "exit_status": "active"},
    {"ticker": "GTLB", "product_exp": -1, "sector": "DevSecOps_Platform", "exit_status": "active"},
    {"ticker": "SNOW", "product_exp": -1, "sector": "Cloud_Data_Platform", "exit_status": "active"},
    {"ticker": "CFLT", "cik": "0001699838", "product_exp": -1, "sector": "Streaming_Data_Infra", "exit_status": "active"},
    {"ticker": "DT",   "product_exp": -1, "sector": "Observability_Infra", "exit_status": "active"},
    {"ticker": "S",    "product_exp": -1, "sector": "Cybersecurity", "exit_status": "active"},
    {"ticker": "TENB", "product_exp": -1, "sector": "Cybersecurity", "exit_status": "active"},
    {"ticker": "VRNS", "product_exp": -1, "sector": "Data_Security", "exit_status": "active"},
    {"ticker": "QLYS", "product_exp": -1, "sector": "Cybersecurity", "exit_status": "active"},
    {"ticker": "RPD",  "product_exp": -1, "sector": "Cybersecurity", "exit_status": "active"},
    {"ticker": "NTNX", "product_exp": -1, "sector": "HybridCloud_Infra", "exit_status": "active"},
    {"ticker": "PLTR", "product_exp": -1, "sector": "Enterprise_AI_Data", "exit_status": "active"},
    {"ticker": "DOCN", "product_exp": -1, "sector": "Cloud_Infra_SMB", "exit_status": "active"},
    {"ticker": "FSLY", "product_exp": -1, "sector": "Edge_Infra", "exit_status": "active"},
    {"ticker": "TWLO", "product_exp": -1, "sector": "Comms_API_Infra", "exit_status": "active"},
    {"ticker": "PD",   "product_exp": -1, "sector": "Incident_Ops_Infra", "exit_status": "active"},
    {"ticker": "AXON", "product_exp": -1, "sector": "PublicSafety_Cloud", "exit_status": "active"},
    # --- Acquired / Taken-Private -1 ---
    {"ticker": "SPLK", "cik": "0001353283", "product_exp": -1, "sector": "Security_SIEM_Obs", "exit_status": "acquired_strategic"},
    {"ticker": "VMW",  "cik": "0001124610", "product_exp": -1, "sector": "Cloud_Virt_Infra", "exit_status": "acquired_strategic"},
    {"ticker": "NEWR", "cik": "0001448056", "product_exp": -1, "sector": "Observability_Infra", "exit_status": "acquired_private"},
    {"ticker": "SUMO", "cik": "0001643269", "product_exp": -1, "sector": "Observability_Infra", "exit_status": "acquired_private"},
    {"ticker": "MNDT", "cik": "0001370880", "product_exp": -1, "sector": "Cybersecurity", "exit_status": "acquired_strategic"},
    {"ticker": "PING", "cik": "0001679826", "product_exp": -1, "sector": "Identity_Auth", "exit_status": "acquired_private"},
    {"ticker": "FORG", "cik": "0001543916", "product_exp": -1, "sector": "Identity_Auth", "exit_status": "acquired_private"},
    {"ticker": "MIME", "cik": "0001644675", "product_exp": -1, "sector": "Email_Security", "exit_status": "acquired_private"},
    {"ticker": "SAIL", "cik": "0002030781", "product_exp": -1, "sector": "Identity_Security", "exit_status": "active"},
    {"ticker": "SWI",  "cik": "0001739942", "product_exp": -1, "sector": "IT_Infra_Mgmt", "exit_status": "acquired_private"},
    {"ticker": "KNBE", "cik": "0001664998", "product_exp": -1, "sector": "Security_Training", "exit_status": "acquired_private"},
]

REV_TAGS = [
    ("us-gaap", "RevenueFromContractWithCustomerExcludingAssessedTax"),
    ("us-gaap", "Revenues"),
    ("us-gaap", "SalesRevenueNet"),
    ("us-gaap", "RevenueFromContractWithCustomerIncludingAssessedTax"),
]
SM_TAGS = [
    ("us-gaap", "SellingAndMarketingExpense"),
    ("us-gaap", "SellingGeneralAndAdministrativeExpense"),  # only flagged separately if pure S&M absent? Let's stick strictly to SellingAndMarketingExpense for clean penetration pricing!
]
SM_PURE_TAGS = [("us-gaap", "SellingAndMarketingExpense")]
OP_TAGS = [("us-gaap", "OperatingIncomeLoss")]

CWC_TOT = [("us-gaap", "ContractWithCustomerLiability")]
CWC_CUR = [("us-gaap", "ContractWithCustomerLiabilityCurrent")]
CWC_NON = [("us-gaap", "ContractWithCustomerLiabilityNoncurrent")]
DR_TOT  = [("us-gaap", "DeferredRevenue")]
DR_CUR  = [("us-gaap", "DeferredRevenueCurrent")]
DR_NON  = [("us-gaap", "DeferredRevenueNoncurrent")]

ALLOWED_FORMS = ("10-Q", "10-K", "10-Q/A", "10-K/A")


def _ssl_ctx() -> ssl.SSLContext:
    ctx = ssl.create_default_context()
    ca = os.environ.get("SSL_CERT_FILE")
    if ca and os.path.exists(ca):
        ctx.load_verify_locations(cafile=ca)
    return ctx


def _fetch_json(url: str, cache_key: str, ctx: ssl.SSLContext, refresh: bool = False) -> Any:
    CACHE_DIR.mkdir(parents=True, exist_ok=True)
    cp = CACHE_DIR / cache_key
    if cp.exists() and not refresh:
        return json.loads(cp.read_text(encoding="utf-8"))
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    with urllib.request.urlopen(req, context=ctx, timeout=25) as resp:
        raw = resp.read().decode("utf-8")
    cp.write_text(raw, encoding="utf-8")
    time.sleep(0.13)
    return json.loads(raw)


def _cal_q(end_date: str) -> str:
    d = datetime.date.fromisoformat(end_date) - datetime.timedelta(days=45)
    q = (d.month - 1) // 3 + 1
    return f"{d.year}Q{q}"


def _extract_duration(
    facts: Dict[str, Any], tags: List[Tuple[str, str]], min_days: int, max_days: int
) -> Dict[str, Dict[str, Any]]:
    out: Dict[str, Dict[str, Any]] = {}
    for prio, (tax, tag) in enumerate(tags):
        arr = facts.get(tax, {}).get(tag, {}).get("units", {}).get("USD", [])
        for row in arr:
            st, en, form = row.get("start"), row.get("end"), row.get("form", "")
            if not (st and en) or form not in ALLOWED_FORMS:
                continue
            if not (START_DATE <= en <= END_DATE):
                continue
            try:
                days = (datetime.date.fromisoformat(en) - datetime.date.fromisoformat(st)).days
            except ValueError:
                continue
            if not (min_days <= days <= max_days):
                continue
            filed = row.get("filed", "")
            cur = out.get(en)
            key = (filed, -prio)
            if cur is None or key > (cur["filed"], -cur["_prio"]):
                out[en] = {
                    "val_m": float(row["val"]) / 1e6,
                    "start": st,
                    "end": en,
                    "days": days,
                    "form": form,
                    "accn": row.get("accn", ""),
                    "filed": filed,
                    "tag": f"{tax}:{tag}",
                    "_prio": prio,
                }
    return out


def _extract_standalone_quarterly(facts: Dict[str, Any], tags: List[Tuple[str, str]]) -> Dict[str, Dict[str, Any]]:
    """Extract 3M standalone quarters + algebraically derive Q4 = FY - 9M when absent."""
    q3m = _extract_duration(facts, tags, 75, 108)
    q9m = _extract_duration(facts, tags, 250, 290)
    fy  = _extract_duration(facts, tags, 345, 385)

    out = dict(q3m)
    for fy_en, fobs in fy.items():
        if fy_en in out:
            continue
        fy_d = datetime.date.fromisoformat(fy_en)
        # Find 9M YTD whose start matches FY start (+/- 5 days) and ends ~91 days before FY end
        best_9m = None
        for ytd_en, yobs in q9m.items():
            gap = (fy_d - datetime.date.fromisoformat(ytd_en)).days
            st_diff = abs((datetime.date.fromisoformat(fobs["start"]) - datetime.date.fromisoformat(yobs["start"])).days)
            if 78 <= gap <= 108 and st_diff <= 7:
                best_9m = yobs
                break
        if best_9m is not None:
            val_q4 = fobs["val_m"] - best_9m["val_m"]
            out[fy_en] = {
                "val_m": val_q4,
                "start": best_9m["end"],
                "end": fy_en,
                "days": (fy_d - datetime.date.fromisoformat(best_9m["end"])).days,
                "form": fobs["form"],
                "accn": fobs["accn"],
                "filed": fobs["filed"],
                "tag": f"{fobs['tag']} [FY-9M]",
                "_prio": fobs["_prio"],
            }
    return out


def _extract_instant_single(facts: Dict[str, Any], tags: List[Tuple[str, str]]) -> Dict[str, Dict[str, Any]]:
    out: Dict[str, Dict[str, Any]] = {}
    for prio, (tax, tag) in enumerate(tags):
        arr = facts.get(tax, {}).get(tag, {}).get("units", {}).get("USD", [])
        for row in arr:
            en, form = row.get("end"), row.get("form", "")
            if not en or row.get("start") or form not in ALLOWED_FORMS:
                continue
            if not (START_DATE <= en <= END_DATE):
                continue
            filed = row.get("filed", "")
            cur = out.get(en)
            key = (filed, -prio)
            if cur is None or key > (cur["filed"], -cur["_prio"]):
                out[en] = {
                    "val_m": float(row["val"]) / 1e6,
                    "end": en,
                    "form": form,
                    "accn": row.get("accn", ""),
                    "filed": filed,
                    "tag": f"{tax}:{tag}",
                    "_prio": prio,
                }
    return out


def _choose_consistent_moat_series(facts: Dict[str, Any], q_dates: set) -> Tuple[str, Dict[str, Dict[str, Any]]]:
    """Select one within-firm consistent Contract Liability / Deferred Revenue definition."""
    cwc_tot = _extract_instant_single(facts, CWC_TOT)
    cwc_cur = _extract_instant_single(facts, CWC_CUR)
    cwc_non = _extract_instant_single(facts, CWC_NON)
    cwc_sum: Dict[str, Dict[str, Any]] = {}
    for dt, cur_obs in cwc_cur.items():
        if dt in cwc_non:
            cwc_sum[dt] = {
                **cur_obs,
                "val_m": cur_obs["val_m"] + cwc_non[dt]["val_m"],
                "tag": f"{cur_obs['tag']}+{cwc_non[dt]['tag']}",
            }

    dr_tot = _extract_instant_single(facts, DR_TOT)
    dr_cur = _extract_instant_single(facts, DR_CUR)
    dr_non = _extract_instant_single(facts, DR_NON)
    dr_sum: Dict[str, Dict[str, Any]] = {}
    for dt, cur_obs in dr_cur.items():
        if dt in dr_non:
            dr_sum[dt] = {
                **cur_obs,
                "val_m": cur_obs["val_m"] + dr_non[dt]["val_m"],
                "tag": f"{cur_obs['tag']}+{dr_non[dt]['tag']}",
            }

    candidates = [
        ("cwc_cur_plus_noncur", cwc_sum),
        ("cwc_total", cwc_tot),
        ("cwc_current_only", cwc_cur),
        ("dr_cur_plus_noncur", dr_sum),
        ("dr_total", dr_tot),
        ("dr_current_only", dr_cur),
    ]
    # Score candidate by overlap with standalone Q dates + preference for total/cur+noncur + ASC 606 tag
    best_name, best_series, best_score = "none", {}, (-1, -1)
    for idx, (name, ser) in enumerate(candidates):
        ov = len(set(ser.keys()) & q_dates)
        # Prefer Total / Current+Noncurrent slightly over Current-only when coverage is within 2 quarters
        tier_bonus = 2 if "plus" in name or "total" in name else 0
        asc_bonus = 1 if name.startswith("cwc") else 0
        # Penalize short overlap heavily
        if ov < 8:
            score = (ov, 0)
        else:
            score = (ov + tier_bonus, asc_bonus - idx)
        if score > best_score:
            best_score = score
            best_name, best_series = name, ser
    return best_name, best_series


def main() -> None:
    ctx = _ssl_ctx()
    tickers_json = _fetch_json("https://www.sec.gov/files/company_tickers.json", "company_tickers.json", ctx)
    t2c = {v["ticker"].upper(): (f"{int(v['cik_str']):010d}", v["title"]) for v in tickers_json.values()}

    panel_rows: List[Dict[str, Any]] = []
    universe_log: List[Dict[str, Any]] = []

    for meta in UNIVERSE:
        tkr = meta["ticker"]
        cik = meta.get("cik")
        title = tkr
        if not cik:
            if tkr not in t2c:
                universe_log.append({**meta, "status": "excluded_no_cik"})
                continue
            cik, title = t2c[tkr]
        elif tkr in t2c:
            title = t2c[tkr][1]

        try:
            cf = _fetch_json(
                f"https://data.sec.gov/api/xbrl/companyfacts/CIK{cik}.json",
                f"cf_{cik}.json",
                ctx,
            )
            title = cf.get("entityName", title)
        except Exception as exc:
            universe_log.append({**meta, "cik": cik, "entity_name": title, "status": f"excluded_fetch_error: {exc}"})
            continue

        facts = cf.get("facts", {})
        q_obs = _extract_standalone_quarterly(facts, REV_TAGS)
        if len(q_obs) < 12:
            universe_log.append({
                **meta, "cik": cik, "entity_name": title,
                "n_rev_q": len(q_obs), "status": "excluded_short_rev_history",
            })
            continue

        m_scheme, m_obs = _choose_consistent_moat_series(facts, set(q_obs.keys()))
        sm_obs = _extract_standalone_quarterly(facts, SM_PURE_TAGS)
        op_obs = _extract_standalone_quarterly(facts, OP_TAGS)

        common_dates = sorted(set(q_obs.keys()) & set(m_obs.keys()))
        # Filter strictly positive Q_t and nonnegative M_t
        valid_pts = [
            dt for dt in common_dates
            if q_obs[dt]["val_m"] > 0.0 and m_obs[dt]["val_m"] >= 0.0
        ]
        # Deduplicate close dates (< 60 days, e.g., 52/53wk re-alignments) keeping latest filed
        dedup_pts: List[str] = []
        for dt in valid_pts:
            if dedup_pts:
                gap = (datetime.date.fromisoformat(dt) - datetime.date.fromisoformat(dedup_pts[-1])).days
                if gap < 60:
                    if q_obs[dt]["filed"] >= q_obs[dedup_pts[-1]]["filed"]:
                        dedup_pts[-1] = dt
                    continue
            dedup_pts.append(dt)

        if len(dedup_pts) < 12:
            universe_log.append({
                **meta, "cik": cik, "entity_name": title, "m_scheme": m_scheme,
                "n_common_q": len(dedup_pts), "status": "excluded_lt12_moat_quarters",
            })
            continue

        mq_ratios = [m_obs[dt]["val_m"] / q_obs[dt]["val_m"] for dt in dedup_pts]
        med_mq = float(statistics.median(mq_ratios))
        if med_mq < 0.25:
            universe_log.append({
                **meta, "cik": cik, "entity_name": title, "m_scheme": m_scheme,
                "n_common_q": len(dedup_pts), "median_m_over_q": round(med_mq, 4),
                "status": "excluded_low_deferred_rev_ratio",
            })
            continue

        # Build firm rows including Implied Billings B_t = Q_t + (M_t - M_{t-1}) when gap in [70, 115] days
        firm_rows: List[Dict[str, Any]] = []
        n_billings_ok = 0
        for idx, dt in enumerate(dedup_pts):
            Q_t = q_obs[dt]["val_m"]
            M_t = m_obs[dt]["val_m"]
            SM_t = sm_obs[dt]["val_m"] if dt in sm_obs else None
            Op_t = op_obs[dt]["val_m"] if dt in op_obs else None

            B_t: Optional[float] = None
            dM_t: Optional[float] = None
            gap_days: Optional[int] = None
            if idx > 0:
                prev_dt = dedup_pts[idx - 1]
                gap_days = (datetime.date.fromisoformat(dt) - datetime.date.fromisoformat(prev_dt)).days
                if 70 <= gap_days <= 115:
                    dM_t = M_t - m_obs[prev_dt]["val_m"]
                    B_t = Q_t + dM_t
                    if B_t > 0.0:
                        n_billings_ok += 1

            calq = _cal_q(dt)
            firm_rows.append({
                "ticker": tkr,
                "cik": cik,
                "entity_name": title,
                "sector": meta["sector"],
                "product_exp": meta["product_exp"],
                "exit_status": meta["exit_status"],
                "m_scheme": m_scheme,
                "period_end": dt,
                "cal_q": calq,
                "Q_m": round(Q_t, 4),
                "M_m": round(M_t, 4),
                "dM_m": round(dM_t, 4) if dM_t is not None else "",
                "B_m": round(B_t, 4) if B_t is not None else "",
                "SM_m": round(SM_t, 4) if SM_t is not None else "",
                "OpInc_m": round(Op_t, 4) if Op_t is not None else "",
                "gap_days": gap_days if gap_days is not None else "",
                "q_tag": q_obs[dt]["tag"],
                "m_tag": m_obs[dt]["tag"],
                "q_accn": q_obs[dt]["accn"],
                "m_accn": m_obs[dt]["accn"],
            })

        if n_billings_ok < 10:
            universe_log.append({
                **meta, "cik": cik, "entity_name": title, "m_scheme": m_scheme,
                "n_common_q": len(dedup_pts), "n_billings_ok": n_billings_ok,
                "median_m_over_q": round(med_mq, 4), "status": "excluded_lt10_billings",
            })
            continue

        # Also deduplicate accidental duplicate cal_q within firm (keep last end_date)
        seen_cq: Dict[str, Dict[str, Any]] = {}
        for fr in firm_rows:
            seen_cq[fr["cal_q"]] = fr
        clean_rows = sorted(seen_cq.values(), key=lambda r: r["period_end"])
        panel_rows.extend(clean_rows)
        universe_log.append({
            **meta,
            "cik": cik,
            "entity_name": title,
            "m_scheme": m_scheme,
            "n_quarters": len(clean_rows),
            "n_billings_ok": n_billings_ok,
            "n_sm_ok": sum(1 for r in clean_rows if r["SM_m"] != ""),
            "median_m_over_q": round(med_mq, 4),
            "first_q": clean_rows[0]["cal_q"],
            "last_q": clean_rows[-1]["cal_q"],
            "status": "included",
        })
        print(
            f"[INC] {tkr:5s} ({meta['exit_status']:18s}, exp={meta['product_exp']:+d}): "
            f"T={len(clean_rows):2d} ({clean_rows[0]['cal_q']}..{clean_rows[-1]['cal_q']}), "
            f"med M/Q={med_mq:.2f}, scheme={m_scheme}"
        )

    # Sort panel_rows cleanly
    panel_rows.sort(key=lambda r: (r["ticker"], r["period_end"]))

    fieldnames = [
        "ticker", "cik", "entity_name", "sector", "product_exp", "exit_status",
        "m_scheme", "period_end", "cal_q", "Q_m", "M_m", "dM_m", "B_m",
        "SM_m", "OpInc_m", "gap_days", "q_tag", "m_tag", "q_accn", "m_accn",
    ]
    with open(OUT_CSV, "w", newline="", encoding="utf-8") as f:
        w = csv.DictWriter(f, fieldnames=fieldnames)
        w.writeheader()
        w.writerows(panel_rows)

    included = [u for u in universe_log if u["status"] == "included"]
    excluded = [u for u in universe_log if u["status"] != "included"]
    summary_counts = {
        "total_candidates": len(universe_log),
        "included_firms": len(included),
        "included_firm_quarters": len(panel_rows),
        "included_by_product_exp": {
            "plus1_exposed": sum(1 for u in included if u["product_exp"] == 1),
            "zero_sor": sum(1 for u in included if u["product_exp"] == 0),
            "minus1_complement": sum(1 for u in included if u["product_exp"] == -1),
        },
        "included_exits_acquired_or_distressed": sum(1 for u in included if u["exit_status"] != "active"),
        "excluded_firms": len(excluded),
    }
    OUT_META.write_text(json.dumps({"summary": summary_counts, "firms": universe_log}, indent=2) + "\n")

    md_lines = [
        "# SEC EDGAR Post-ASC-606 Observable-M SaaS & Cloud Panel Provenance (V5)",
        "",
        f"- **Generated**: `{datetime.date.today().isoformat()}` via live `data.sec.gov/api/xbrl/companyfacts`",
        f"- **Window**: Post-ASC-606 quarterly US-GAAP filings (`{START_DATE}` to `{END_DATE}`)",
        f"- **Pre-specified inclusion rules**: (1) >= 12 common quarterly observations with positive Revenue $Q_t$ and consistent Contract Liability / Deferred Revenue $M_t$ tag series; (2) firm median $M_t / Q_t \\ge 0.25$; (3) >= 10 consecutive-quarter Implied Billings observations $B_t = Q_t + \\Delta M_t$ (quarter gap 70–115 days).",
        f"- **Included firms**: **{summary_counts['included_firms']}** issuers (**{summary_counts['included_firm_quarters']}** firm-quarters), including **{summary_counts['included_exits_acquired_or_distressed']}** historically acquired, taken-private, or distressed issuers.",
        f"- **Product Exposure breakdown (`product_exp`)**: `+1` Exposed = {summary_counts['included_by_product_exp']['plus1_exposed']}, `0` System-of-Record = {summary_counts['included_by_product_exp']['zero_sor']}, `-1` AI-Complement Infra/Sec = {summary_counts['included_by_product_exp']['minus1_complement']}.",
        "",
        "## Included Panel Firms",
        "",
        "| Ticker | CIK | Entity | Exp | Exit Status | Quarters | Span | Med M/Q | M Scheme |",
        "|---|---|---|---:|---|---:|---|---:|---|",
    ]
    for u in sorted(included, key=lambda x: (x["product_exp"], x["ticker"]), reverse=True):
        md_lines.append(
            f"| {u['ticker']} | `{u['cik']}` | {u['entity_name']} | {u['product_exp']:+d} | "
            f"{u['exit_status']} | {u['n_quarters']} | {u['first_q']}–{u['last_q']} | "
            f"{u['median_m_over_q']:.2f} | `{u['m_scheme']}` |"
        )
    md_lines.extend(["", "## Excluded Candidates (Pre-Specified Filters)", "", "| Ticker | Reason | Details |", "|---|---|---|"])
    for u in excluded:
        md_lines.append(f"| {u['ticker']} | `{u['status']}` | {u.get('median_m_over_q', u.get('n_rev_q', ''))} |")

    OUT_MD.write_text("\n".join(md_lines) + "\n", encoding="utf-8")
    print("\n=== PANEL SUMMARY ===")
    print(json.dumps(summary_counts, indent=2))


if __name__ == "__main__":
    main()
