#!/usr/bin/env python3
"""Strictly scoped Lean 4.33 integer-divisibility proof compatibility repair.
Only exact proof-body blocks are replaced. No statement/definition edits.
Apply the same repair to original and previously validated staged proof copies.
"""
import hashlib
import json
from pathlib import Path
import sys

GROUPS = [
  [
    "CommonFactor",
    "Recovery_cubic_content",
    [
      [
        "    convert hs using 1\n    unfold p Eisenstein.norm\n    ring",
        "    obtain ⟨portDvdWitness, portDvdEq⟩ := hs\n    refine ⟨portDvdWitness, ?_⟩\n    rw [← portDvdEq] <;> (try unfold p Eisenstein.norm) <;> ring"
      ],
      [
        "    convert hh using 1\n    change d1 v * d2 v = _\n    rw [ha,hb]\n    unfold j\n    ring",
        "    obtain ⟨portDvdWitness, portDvdEq⟩ := hh\n    refine ⟨portDvdWitness, ?_⟩\n    calc\n      d1 v * d2 v =\n          j v * (x*z) + p v * (v.c*x*w + (v.a + v.b - v.c)*z*y + p v*y*w) := by\n        rw [ha,hb]\n        unfold j\n        ring\n      _ = g * portDvdWitness := portDvdEq"
      ],
      [
        "    convert H using 1\n    dsimp [h, height]\n    ring",
        "    obtain ⟨portDvdWitness, portDvdEq⟩ := H\n    refine ⟨portDvdWitness, ?_⟩\n    rw [← portDvdEq] <;> (try dsimp [h, height]) <;> ring"
      ],
      [
        "    convert dvd_add ga gc using 1\n    ring",
        "    obtain ⟨portDvdWitness, portDvdEq⟩ := dvd_add ga gc\n    refine ⟨portDvdWitness, ?_⟩\n    rw [← portDvdEq] <;> ring"
      ]
    ]
  ],
  [
    "CubicDirection",
    "Recovery_exists_cubic_direction",
    [
      [
        "    convert H using 1\n    dsimp [p0]\n    ring",
        "    obtain ⟨portDvdWitness, portDvdEq⟩ := H\n    refine ⟨portDvdWitness, ?_⟩\n    rw [← portDvdEq] <;> (try dsimp [p0]) <;> ring"
      ],
      [
        "    convert H using 1\n    dsimp [q0]\n    ring",
        "    obtain ⟨portDvdWitness, portDvdEq⟩ := H\n    refine ⟨portDvdWitness, ?_⟩\n    rw [← portDvdEq] <;> (try dsimp [q0]) <;> ring"
      ]
    ]
  ],
  [
    "EisensteinNorm",
    "Eisenstein_exists_norm_direction",
    [
      [
        "  convert dvd_sub hx hy using 1\n  simp only [sub_re, sub_im]\n  ring",
        "  obtain ⟨portDvdWitness, portDvdEq⟩ := dvd_sub hx hy\n  refine ⟨portDvdWitness, ?_⟩\n  rw [← portDvdEq] <;> (try simp only [sub_re, sub_im]) <;> ring"
      ],
      [
        "  convert h using 1\n  simp only [mul_re, mul_im]\n  ring",
        "  obtain ⟨portDvdWitness, portDvdEq⟩ := h\n  refine ⟨portDvdWitness, ?_⟩\n  rw [← portDvdEq] <;> (try simp only [mul_re, mul_im]) <;> ring"
      ],
      [
        "  convert h using 1\n  unfold intNorm\n  ring",
        "  obtain ⟨portDvdWitness, portDvdEq⟩ := h\n  refine ⟨portDvdWitness, ?_⟩\n  rw [← portDvdEq] <;> (try unfold intNorm) <;> ring"
      ],
      [
        "    convert h using 1\n    unfold norm\n    ring",
        "    obtain ⟨portDvdWitness, portDvdEq⟩ := h\n    refine ⟨portDvdWitness, ?_⟩\n    rw [← portDvdEq] <;> (try unfold norm) <;> ring"
      ],
      [
        "    convert hh using 1\n    unfold norm\n    ring",
        "    obtain ⟨portDvdWitness, portDvdEq⟩ := hh\n    refine ⟨portDvdWitness, ?_⟩\n    rw [← portDvdEq] <;> (try unfold norm) <;> ring"
      ],
      [
        "    convert hg using 1\n    dsimp [r,s]\n    ring",
        "    obtain ⟨portDvdWitness, portDvdEq⟩ := hg\n    refine ⟨portDvdWitness, ?_⟩\n    rw [← portDvdEq] <;> (try dsimp [r,s]) <;> ring"
      ],
      [
        "    convert H using 1\n    ring",
        "    obtain ⟨portDvdWitness, portDvdEq⟩ := H\n    refine ⟨portDvdWitness, ?_⟩\n    rw [← portDvdEq] <;> ring"
      ]
    ]
  ],
  [
    "IntegerLift",
    "Recovery_exists_lift",
    [
      [
        "  · convert dvd_add h1 hu1 using 1\n    ring",
        "  · obtain ⟨portDvdWitness, portDvdEq⟩ := dvd_add h1 hu1\n    refine ⟨portDvdWitness, ?_⟩\n    rw [← portDvdEq] <;> ring"
      ],
      [
        "  · convert dvd_add h2 hu2 using 1\n    ring",
        "  · obtain ⟨portDvdWitness, portDvdEq⟩ := dvd_add h2 hu2\n    refine ⟨portDvdWitness, ?_⟩\n    rw [← portDvdEq] <;> ring"
      ],
      [
        "    convert dvd_add (dvd_mul_of_dvd_left ht1 (d2*d3)) H using 1\n    ring",
        "    obtain ⟨portDvdWitness, portDvdEq⟩ := dvd_add (dvd_mul_of_dvd_left ht1 (d2*d3)) H\n    refine ⟨portDvdWitness, ?_⟩\n    rw [← portDvdEq] <;> ring"
      ],
      [
        "    convert dvd_add (dvd_mul_of_dvd_left ht2 (d1*d3)) H using 1\n    ring",
        "    obtain ⟨portDvdWitness, portDvdEq⟩ := dvd_add (dvd_mul_of_dvd_left ht2 (d1*d3)) H\n    refine ⟨portDvdWitness, ?_⟩\n    rw [← portDvdEq] <;> ring"
      ],
      [
        "    convert dvd_add (dvd_mul_of_dvd_left ht3 (d1*d2)) H using 1\n    ring",
        "    obtain ⟨portDvdWitness, portDvdEq⟩ := dvd_add (dvd_mul_of_dvd_left ht3 (d1*d2)) H\n    refine ⟨portDvdWitness, ?_⟩\n    rw [← portDvdEq] <;> ring"
      ],
      [
        "  convert h using 1\n  ring",
        "  obtain ⟨portDvdWitness, portDvdEq⟩ := h\n  refine ⟨portDvdWitness, ?_⟩\n  rw [← portDvdEq] <;> ring"
      ],
      [
        "    convert coordinate_modulus (o := d3*x2+d2*x3) hc1 ht1 using 1\n    ring",
        "    obtain ⟨portDvdWitness, portDvdEq⟩ := coordinate_modulus (o := d3*x2+d2*x3) hc1 ht1\n    refine ⟨portDvdWitness, ?_⟩\n    rw [← portDvdEq] <;> ring"
      ],
      [
        "    convert coordinate_modulus (o := d3*x1+d1*x3) hc2 ht2 using 1\n    ring",
        "    obtain ⟨portDvdWitness, portDvdEq⟩ := coordinate_modulus (o := d3*x1+d1*x3) hc2 ht2\n    refine ⟨portDvdWitness, ?_⟩\n    rw [← portDvdEq] <;> ring"
      ],
      [
        "    convert coordinate_modulus (o := d2*x1+d1*x2) hc3 ht3 using 1\n    ring",
        "    obtain ⟨portDvdWitness, portDvdEq⟩ := coordinate_modulus (o := d2*x1+d1*x2) hc3 ht3\n    refine ⟨portDvdWitness, ?_⟩\n    rw [← portDvdEq] <;> ring"
      ],
      [
        "    convert igcd_right (height v) (tailNorm v) using 1\n    unfold tailNorm Eisenstein.norm\n    ring",
        "    have hnorm : Eisenstein.norm v.a (-v.c) = tailNorm v := by\n      simp only [Eisenstein.norm, tailNorm]\n      ring\n    rw [hnorm]\n    exact igcd_right (height v) (tailNorm v)"
      ],
      [
        "    convert dvd_sub (dvd_add ha2 hb2) hc2 using 1\n    ring",
        "    obtain ⟨portDvdWitness, portDvdEq⟩ := dvd_sub (dvd_add ha2 hb2) hc2\n    refine ⟨portDvdWitness, ?_⟩\n    rw [← portDvdEq] <;> ring"
      ],
      [
        "    convert dvd_sub ha3 hc3 using 1\n    ring",
        "    obtain ⟨portDvdWitness, portDvdEq⟩ := dvd_sub ha3 hc3\n    refine ⟨portDvdWitness, ?_⟩\n    rw [← portDvdEq] <;> ring"
      ],
      [
        "    convert Int.dvd_neg.mpr hc3' using 1\n    ring",
        "    obtain ⟨portDvdWitness, portDvdEq⟩ := Int.dvd_neg.mpr hc3'\n    refine ⟨portDvdWitness, ?_⟩\n    rw [← portDvdEq] <;> ring"
      ]
    ]
  ]
]

def sha(text):
    return hashlib.sha256(text.encode("utf-8")).hexdigest()

def main():
    out = Path(sys.argv[1])
    report = []
    pending = {}
    for module, suffix, replacements in GROUPS:
        name = "FourCubes_" + suffix
        paths = [
            Path("FourCubes", module + ".lean"),
            out / "staging/platform/Solutions" / ("Sol_" + name + ".lean"),
            out / "staging/replay/Theorems" / ("Thm_" + name + ".lean"),
        ]
        for path in paths:
            old = path.read_text(encoding="utf-8")
            new = old
            for before, after in replacements:
                if new.count(before) != 1:
                    raise RuntimeError(("expected exactly one repair site", str(path), before, new.count(before)))
                new = new.replace(before, after, 1)
            pending[path] = new
            report.append({"path": str(path), "proof_repairs": len(replacements),
                           "before": sha(old), "after": sha(new)})
    # Validate every replacement before changing any file.
    for path, new in pending.items():
        path.write_text(new, encoding="utf-8")
    (out / "proof-port-repairs.json").write_text(json.dumps(report, indent=2) + "\n")
    print("Applied 26 guarded proof repairs to original, solution and replay copies.")
    for row in report:
        print(row["path"], row["proof_repairs"])

if __name__ == "__main__":
    main()
