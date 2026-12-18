#!/usr/bin/env python3
"""
Cell-parsed TeX parity, outward-interval containment, branding, and dash audit
for paper/main.tex.
Verifies every numerical cell in Tables 2 and 3 against hp_summary.json,
verifies outward-directed interval containment for inline constants against
zero_float_summary.json, canonical author spelling, zero prohibited dashes,
and single \\documentclass.
"""

from fractions import Fraction
import json
import os
import re

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TEX_PATH = os.path.join(REPO, "paper", "main.tex")
ZF_PATH = os.path.join(REPO, "verify", "zero_float_summary.json")
HP_PATH = os.path.join(REPO, "verify", "hp_summary.json")


def parse_tabular_rows(tex, label):
    """Extract data rows (list of stripped cells) from the table containing \\label{label}."""
    idx = tex.find(r"\label{" + label + "}")
    assert idx != -1, f"Table label {label} not found"
    start = tex.find(r"\begin{tabular}", idx)
    end = tex.find(r"\end{tabular}", start)
    block = tex[start:end]
    mid = block.find(r"\midrule")
    bot = block.find(r"\bottomrule")
    body = block[mid + len(r"\midrule"):bot].strip()
    rows = []
    for line in body.splitlines():
        line = line.strip()
        if not line or line.startswith("%") or line == r"\midrule":
            continue
        line = re.sub(r"\\\\\s*$", "", line)
        cells = [c.strip() for c in line.split("&")]
        rows.append(cells)
    return rows


def clean_num(cell):
    """Parse TeX formatted number like '$5.96205 \\times 10^{-6}$', '\\textbf{2.666462}', '$-0.009374$'."""
    s = cell.replace(r"\textbf{", "").replace("}", "").replace("$", "").strip()
    m = re.match(r"^(-?[0-9.]+)\s*\\times\s*10\^\{?(-?\d+)\}?$", s)
    if m:
        return float(m.group(1)) * (10.0 ** int(m.group(2)))
    return float(s)


def main():
    with open(TEX_PATH, "r", encoding="utf-8") as fp:
        tex = fp.read()
    with open(ZF_PATH, "r", encoding="utf-8") as fp:
        zf = json.load(fp)
    with open(HP_PATH, "r", encoding="utf-8") as fp:
        hp = json.load(fp)

    # 1. Single \documentclass check
    assert tex.count(r"\documentclass") == 1, "Expected exactly 1 \\documentclass"

    # 2. Canonical author branding check (Lluis Eriksson, ZERO accent)
    assert r"\author{Lluis Eriksson}" in tex
    assert "pdfauthor={Lluis Eriksson}" in tex
    assert "Lluís" not in tex and r"Llu\'is" not in tex and r"Llu\'{\i}s" not in tex

    # 3. Zero prohibited dashes (-- / --- / en-dash / em-dash) in TeX source
    for ch, name in [("--", "double-hyphen"), ("\u2013", "en-dash"), ("\u2014", "em-dash")]:
        assert ch not in tex, f"Prohibited dash {name} found in paper/main.tex"

    # 4. Never claim Lean is axiom-free or 60-digit precision
    assert "axiom-free" not in tex.lower() and "no axioms" not in tex.lower()
    assert "60-digit" not in tex.lower()

    # 5. Parse Table 2 (tab:n3) cell-by-cell against hp_summary.json (tight tolerances)
    rows_n3 = parse_tabular_rows(tex, "tab:n3")
    hp_n3 = hp["theorem2"]["t_table"]
    assert len(rows_n3) == len(hp_n3), f"tab:n3 row count mismatch: {len(rows_n3)} vs {len(hp_n3)}"
    for tex_row, ref in zip(rows_n3, hp_n3):
        assert len(tex_row) == 5
        assert abs(clean_num(tex_row[0]) - float(ref["t"])) < 1e-12
        assert abs(clean_num(tex_row[1]) - float(ref["s_min_candidate"])) < 1e-12
        assert abs(clean_num(tex_row[2]) - float(ref["diff_candidate"])) <= 1e-5 * float(ref["diff_candidate"])
        assert abs(clean_num(tex_row[3]) - float(ref["asym_pred"])) <= 1e-5 * float(ref["asym_pred"])
        assert abs(clean_num(tex_row[4]) - float(ref["ratio_diff_over_asym"])) < 1e-4

    # 6. Parse Table 3 (tab:finite_n) cell-by-cell against hp_summary.json (tight tolerances)
    rows_fn = parse_tabular_rows(tex, "tab:finite_n")
    hp_fn = hp["theorem4"]["finite_rows"]
    assert len(rows_fn) == len(hp_fn), f"tab:finite_n row count mismatch: {len(rows_fn)} vs {len(hp_fn)}"
    for tex_row, ref in zip(rows_fn, hp_fn):
        assert len(tex_row) == 6
        assert int(tex_row[0]) == ref["N"]
        assert abs(clean_num(tex_row[1]) - float(ref["H_N_minus_1"])) < 1e-6
        assert abs(clean_num(tex_row[2]) - float(ref["mub_basis_lb"])) < 1e-6
        assert abs(clean_num(tex_row[3]) - float(ref["haar_max_heuristic"])) < 5e-5
        assert abs(clean_num(tex_row[4]) - float(ref["mub_width_lb"])) < 1e-6
        assert abs(clean_num(tex_row[5]) - float(ref["haar_width_heuristic"])) < 5e-5
        assert ref["heuristic_below_mub_lb"] == (ref["N"] >= 17)

    # 7. Exact outward-interval containment checks for inline printed constants
    m_k3 = re.search(r"K_3\s*\\;:?=\\;\s*\\frac\{\\ln 432 - 4\}\{96\}\s*\\approx\s*([0-9]+(?:\.[0-9]+)?)", tex)
    assert m_k3, "Inline K3 approximation not found"
    k3_printed = Fraction(m_k3.group(1))
    k3_lo = Fraction(zf["theorem2"]["K3_interval"][0])
    k3_hi = Fraction(zf["theorem2"]["K3_interval"][1])
    # Rounded to 8 decimal places -> must lie within 5e-9 of the certified outward interval
    assert k3_lo - Fraction(5, 10**9) <= k3_printed <= k3_hi + Fraction(5, 10**9)

    m_omg = re.search(r"1 - \\gamma\s*\\approx\s*([0-9]+(?:\.[0-9]+)?)", tex)
    assert m_omg, "Inline 1 - gamma approximation not found"
    omg_printed = Fraction(m_omg.group(1))
    omg_lo = Fraction(zf["theorem4"]["one_minus_gamma_interval"][0])
    omg_hi = Fraction(zf["theorem4"]["one_minus_gamma_interval"][1])
    assert omg_lo - Fraction(5, 10**7) <= omg_printed <= omg_hi + Fraction(5, 10**7)

    # Strict directed lower-bound checks for N0 and N1 margins in paper
    m_n0 = re.search(r"F_0\(N_0\)\s*-\s*\\ln 2\s*>\s*([0-9]+(?:\.[0-9]+)?)", tex)
    assert m_n0, "Inline F0(N0) - ln 2 bound not found"
    assert Fraction(m_n0.group(1)) <= Fraction(zf["theorem4"]["N0_margin_lo"])

    m_n1 = re.search(r"F_1\(N_1\)\s*>\s*([0-9]+(?:\.[0-9]+)?)", tex)
    assert m_n1, "Inline F1(N1) bound not found"
    assert Fraction(m_n1.group(1)) <= Fraction(zf["theorem4"]["N1_margin_lo"])

    assert zf["theorem4"]["N0"] == 20000 and "20{,}000" in tex
    assert zf["theorem4"]["N1"] == 110000 and "110{,}000" in tex

    print("TEX_PARITY_ALL_PASS")


if __name__ == "__main__":
    main()
