# Theorem 3.11(b) — development notes

The target is `EventualGenericAtoms k`. See FeedbackDet.lean for the proved
reduction `atoms_of_factor_property` and the intermediate statement
`PencilFactorProperty k`. See Absolute.lean for the proved descent of tuple
irreducibility through every extension of ℂ. The proof is checked in Incidence, IncidenceRank, RankLift,
IncidenceDerivative, Cofactor, Divisor, Specialization, Path and AlgebraicInputs.
The final declaration is `PolynomialWigner.Paper45.genericAtoms`.

Fix A with d rows and n > d² + 1. Put R = ℂ[Z], with kn² variables as
in `EntryRing`, M = I − Σ Aᵢ ⊗ Zᵢ, Δ = det M. We have Δ(0)=1.
Use a kernel column y indexed by (a,b) as the d × n matrix Y whose
column b is y(·,b). Stack the transposes of Zᵢ in one (kn) × n matrix H.
Set B(Y) = [A₁Y … AₖY]. Thus My corresponds to Y − B(Y)H.

## A generic point on each divisor

For any irreducible divisor g of Δ take K = Frac(R/(g)) and let a bar
denote reduction to K. Pick a nonzero kernel vector of M over K.
Factor its matrix Y into U V, of shapes d × r and r × n, where r is
the dimension of the column space S of Y. Lift U,V separately to R
after multiplying by nonzero common denominators. This scales Y by a
nonzero element of K and preserves S and the kernel equation. From here
write y for the flattened polynomial product UV. There is a polynomial
column b satisfying M y = g b.

Differentiate this equality with respect to one variable Zᵢ[a,c] and
reduce modulo g. The resulting column with Aᵢ Y[:,c] in physical slot a
and zero elsewhere belongs to

    range(M restricted to {flatten(U' V + U V')}) + span(b).

This follows by the product rule, since the derivative of M has the
minus sign. These columns span one copy per physical slot of
T = Σ Aᵢ S. Write t = dim T. Therefore nt ≤ dr + rn + 1. Also S ≤ T by
the kernel equation. If S is proper then t ≥ r+1 by absolute
irreducibility, contradicting n > d²+1. Hence B(Y) is onto and the range
of M together with b spans the full space. This avoids any assumption
of smoothness or separability of Δ.

Write Δ = g h. Over R we have adj(M) b = h y by cancellation of g.
After reduction adj(M) b ≠ 0. Pick i with yᵢ ≠ 0. In any
expression z = Mx − tb subtract (xᵢ/yᵢ)y from x to set the i-th
coordinate to zero. Replacing column i of M by b therefore gives a
surjective square matrix. Cramer's rule identifies this determinant with
the i-th entry of adj(M) b.
Consequently h is nonzero modulo g. Specialize to a complex point
where h stays nonzero, the kernel column stays nonzero and B(Y) stays
onto. A nonzero minor or a right inverse with cleared denominators
certifies the last assertion. Use `specializeAvoid`.

## No two nonunit factors

If Δ = u v with both factors nonunits, choose one irreducible divisor
of each factor. The preceding construction gives two complex solutions
(Y,H) of Y = B(Y)H with B(Y) onto. At one solution v is nonzero and
at the other u is nonzero. Choose right inverses C of B(Y) there.
Interpolate the two triples (Y,H,C) linearly over ℂ[t]. Put
D = B(Y) C and q = det D, so q(0) = q(1) = 1. Replace H by

    H + C adj(D) (Y − B(Y)H) / q.

Over ℂ(t) the corrected tuple satisfies the kernel equation, Y ≠ 0,
and hence Δ vanishes. Either u or v vanishes over ℂ(t). Evaluate
at t = 0,1, where the denominators are 1 and the corrections vanish.
This contradicts the two nonvanishing values. The Lean proof works
in the localization at q so that both specializations are ring maps.

## Independence

This route uses neither Proposition 3.12 nor either universality endpoint.
In particular the input to 3.12 may use the algebraic irreducibility proof
for minimal *feedback* tuples over arbitrary free atoms in the copied library.
It must never assume normalized-pencil irreducibility for arbitrary Schur data.
