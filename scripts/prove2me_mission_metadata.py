# Private research-paper Mission: existing verified references only.
NAME = "A Complete Integer Polynomial Parametrization of the Four-Cube Equation"
GOAL = "FourCubes.ordered_four_cube_equation"
READING_ORDER = [
    "FourCubes_Forward", "FourCubes_CommonFactor", "FourCubes_Ordered",
    "FourCubes_EisensteinNorm", "FourCubes.formula_cubeSum",
    "FourCubes.Recovery.exists_good_order", "FourCubes.Recovery.exists_cubic_direction",
    "FourCubes.Recovery.cubic_content", "FourCubes.Eisenstein.exists_norm_direction",
    "FourCubes.Recovery.exists_lift", "FourCubes.formula_of_recovered_cubic",
    "FourCubes.ordered_solution_preimage", GOAL,
]
DESCRIPTION = r"""## Motivation

A basic question about a Diophantine equation is whether a finite collection of polynomial maps can describe its entire set of integer solutions. For the equation $x^3+y^3+z^3+w^3=0$, the issue is not simply finding many solutions or obtaining rational points on a cubic surface. The parameters must range independently over the integers, and the resulting coordinates must already be the desired integers. Primitive normalization by an input-dependent greatest common divisor is not an integer polynomial operation. Earlier parametrizations involving such normalization motivate the finite polynomial coverage question posed by Vaserstein in Example 11, p. 985, of his [2010 paper](https://doi.org/10.4007/annals.2010.171.979). Wang Mite's [English preprint v1.2](https://mandolin.github.io/mandolin-maths-base/four-cubes/four-cubes-v1.2-en.pdf), dated 7 December 2026, gives a concrete finite cover.

## Setting

Let $S=\{(x,y,z,w)\in\mathbb Z^4:x^3+y^3+z^3+w^3=0\}$. A **primitive** nonzero quadruple has positive greatest common divisor equal to one. The set $S$ also contains nonprimitive quadruples, arbitrary signs, zero coordinates, and the zero quadruple itself.

Let $G:\mathbb Z^{11}\to\mathbb Z^4$ be the particular polynomial map in equations (1)–(2) of Section 1 of the preprint. Its eleven inputs are $(u,v,n,r_1,s_1,r_2,s_2,r_3,s_3,t,k)$. Calculations use pairs of integer coefficients in the basis $1,\omega$, with $\omega^2=-1-\omega$. Conjugation, multiplication, and the linear map $\lambda(a+b\omega)=a-2b$ are integer polynomial operations on these coefficient pairs. The six factors $H_1,\ldots,H_6$ are the fixed polynomials in equation (2), using the three norms $r_i^2+r_is_i+s_i^2$. The coordinates are
$$G=k\big(\lambda(\bar H_1H_3H_6),-\lambda(\bar H_2H_4\bar H_6),-\lambda(H_1\bar H_4\bar H_5),\lambda(H_2\bar H_3H_5)\big).$$
These formulas are defined at every input; no nonzero norm assumption is imposed on forward evaluation. Write $\rho(x,y,z,w)=(x,z,w,y)$ for the fixed rotation of the last three positions.

## Formalization targets

The single goal is the Section 1 coverage theorem:
$$S=G(\mathbb Z^{11})\cup\rho G(\mathbb Z^{11})\cup\rho^2G(\mathbb Z^{11}).$$
Equivalently, for every ordered integer quadruple $X$, the equation holds if and only if there is a tuple of eleven integers with $X=G(p)$, $X=\rho G(p)$, or $X=\rho^2G(p)$. Both implications are part of the goal. The soundness milestone states that every $G(p)$ belongs to $S$. The other milestones specify the normalization of cyclic order, primitive auxiliary cubic direction, exact content factorization, the Eisenstein norm-direction lemma, the simultaneous integral lift, cancellation, and existence of a preimage. They are references to already verified Lean declarations, not new open conjectures.

## Significance

The equality is an exact integer cover by three fixed output maps. It is stronger than a description of rational directions or a formula producing a multiple of each primitive solution. The integer $k$ is already a coordinate of the freely chosen input, and no postprocessing division or test is needed. An existential preimage theorem does not by itself provide an executable, optimized inverse function. The formal development makes the precise forward and reverse implications, including zero and other degenerate cases, available as machine-checked statements with reusable intermediate results. All nine proof nodes have been verified in Lean 4.33.1 on Prove2Me; the original development was also checked in Lean 4.30.0. The references preserve the verified declarations and their dependency structure.

## Difficulty

A rational parametrization of the surface need not be an exact integer polynomial parametrization. Clearing denominators can introduce a variable common factor, and dividing that factor out after evaluation changes the allowed class of functions. A proof of equality of the ranges must control the full common factor, including its prime-power multiplicities, not merely its radical. It must also handle solutions with cancelling pairs or zero coordinates, and inputs at which one or more norms vanish. Cancelling a polynomial identity in an integral domain is not the same as cancelling a numerical value that may equal zero. These are distinct requirements of the forward and inverse coverage statements.

## Formalization scope

The Lean types are **FourCubes.Parameters Int**, with eleven unrestricted integer fields; **FourCubes.Triple Int**; and **FourCubes.Quadruple Int**, with four ordered coordinates. The map FourCubes.formula evaluates the explicit ring expressions. The operations on the coefficient-pair type implement multiplication and conjugation using integer arithmetic, and Quadruple.rotate is the particular three-cycle stated above. The goal FourCubes.ordered_four_cube_equation is an equivalence for every integer quadruple, with no primitive restriction in its hypotheses. All four definition modules and eight supporting theorem milestones are included. The norm-direction and exact content results have their respective positivity and coprimality hypotheses; the simultaneous lift includes a freely prescribed scale.

This mission covers the finite polynomial parametrization theorem and its proof infrastructure in Sections 1–5. It does **not** claim formal verification of the lower bound on the number of fixed polynomial maps, a minimum number of parameters, uniqueness of the normalized cyclic order, the comparison of other parametrizations, or the obstruction to uniform exact substitution discussed elsewhere in the preprint. Those distinctions matter when citing the formalization. The proof files use Mathlib at revision 0df444a360eaa60ab8c11dca51a86af692955474, with Lean 4.33.1. The original source snapshot is linked below under Apache-2.0. The formalization was developed through human-directed mathematical research and AI-assisted Lean work (ChatGPT/Codex). Mechanical verification is distinct from a human review of correspondence between the preprint and formal statements.

## Selected references

- Wang Mite, *A Complete Integer Polynomial Parametrization of the Four-Cube Equation*, English preprint v1.2 (7 December 2026). [Paper](https://mandolin.github.io/mandolin-maths-base/four-cubes/four-cubes-v1.2-en.pdf) · [Hexagon record](https://hexagonmath.org/2612.00824v1).
- L. Vaserstein, *Polynomial parametrization for the solutions of Diophantine equations and arithmetic groups*, Annals of Mathematics 171 (2010), 979–1009, Example 11, p. 985. [DOI](https://doi.org/10.4007/annals.2010.171.979).
- R. Gar-El and L. Vaserstein, *On the Diophantine Equation $a^3+b^3+c^3+d^3=0$*, Journal of Number Theory 94 (2002), 219–223. [DOI](https://doi.org/10.1006/jnth.2001.2737).
- A. Choudhry, *On Equal Sums of Cubes*, Rocky Mountain Journal of Mathematics 28 (1998), 1251–1257. [DOI](https://doi.org/10.1216/rmjm/1181071714).
- [Lean source, original fixed snapshot](https://github.com/mandolin/mandolin-maths-four-cubes-lean/tree/654c1e2b3b4821971a741781142a89a53731413a) and [Lean 4.33.1 migration verification](https://github.com/mandolin/mandolin-maths-four-cubes-lean/actions/runs/48836387501).
"""
MILESTONES = {
    "FourCubes.formula_cubeSum": (
        "Section 1 — Soundness of the explicit map",
        r"With $G$ exactly the eleven-input map in equations (1)–(2), show $\sum_{i=1}^4G_i(p)^3=0$ for every $p\in\mathbb Z^{11}$, including when a norm factor or the scale is zero. This is the forward half of the coverage theorem; Section 5 supplies the polynomial cancellation identity."
    ),
    "FourCubes.Recovery.exists_good_order": (
        "Section 2 — Existence of the normalized cyclic order",
        r"Let $X=(x,y,z,w)$ have cube sum zero, with at least one coordinate not divisible by 3. At least one of $X,\rho X,\rho^2 X$ satisfies $x+y\equiv0\pmod 3$ and $x+z\equiv-y-w\not\equiv0\pmod 3$. This milestone asserts existence only, not uniqueness."
    ),
    "FourCubes.Recovery.exists_cubic_direction": (
        "Sections 2–3 — Primitive cubic direction",
        r"Given an integer solution $X$ satisfying the normalized order, there exists $(a,b,c)\in\mathbb Z^3$ with $h=a-b>0$, $3\nmid h$, and $\gcd(a,b,c)=1$. For $P=a^2+ab+b^2$, $J=c(a+b-c)$, $Q=P-3J$, and $F=Q(a,c,-b,-c)+P(c,c-a,-c,b-c)$, it satisfies $(-y-w)F=hPX$. This is the cleared-denominator identity, before exact lifting."
    ),
    "FourCubes.Recovery.cubic_content": (
        "Section 3 — Exact common-factor theorem",
        r"For a primitive triple $(a,b,c)$ with $h=a-b>0$ and $3\nmid h$, let $P,Q,F$ be as in the preceding milestone. Put $d_1=\gcd(c,P)$, $d_2=\gcd(a+b-c,P)$, $d_3=\gcd(h,a^2-ac+c^2)$. The gcd of the four coordinates of $F$ equals $d_1d_2d_3$, and each pair of the $d_i$ is coprime."
    ),
    "FourCubes.Eisenstein.exists_norm_direction": (
        "Section 4 — Norm lemma",
        r"Suppose $d>0$, $d\mid m^2+mn+n^2$, and $\gcd(d,m,n)=1$. There exist $r,s,t\in\mathbb Z$ with $r^2+rs+s^2=d$, $d\mid m-tr$, $d\mid n-ts$, and $\gcd(d,s)=1$. The last condition is automatic when $d=1$. The quantification includes composite moduli."
    ),
    "FourCubes.Recovery.exists_lift": (
        "Section 4 — Simultaneous integer lift",
        r"Given a primitive triple $v=(a,b,c)$ with $a-b>0$ and $3\nmid(a-b)$, and any integer $k$, there exists an eleven-integer input $p$ whose recovery vector $R(p)$ in the translation formula equals $v$, whose product of norms $D(p)$ equals the content of $F(v)$, and whose scale equals $k$. This depends on the exact content and norm lemmas."
    ),
    "FourCubes.formula_of_recovered_cubic": (
        "Section 5 — Exact cancellation and scale recovery",
        r"For an input $p$ and an integer quadruple $X$, if $D(p)\ne0$ and $F(R(p))=D(p)X$, then $G(p)=p.k\,X$. This is the cancellation consequence of the factor identity in Section 5."
    ),
    "FourCubes.ordered_solution_preimage": (
        "Section 5 — Exact coverage of ordered solutions",
        r"For every $X\in\mathbb Z^4$ with cube sum zero, some unrestricted integer input $p$ satisfies $X=G(p)$, $X=\rho G(p)$, or $X=\rho^2G(p)$. Include the zero solution and every integer scale. This is the reverse half of the coverage goal."
    ),
}
