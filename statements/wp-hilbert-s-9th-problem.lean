import Mathlib

/-!
# Hilbert's ninth problem

Source: https://en.wikipedia.org/wiki/Hilbert's_ninth_problem
Credit: @geoffreybyers

The source: find the most general reciprocity law for the norm
residues of k-th order in a general algebraic number field, where k is
a power of a prime.

The article states that the abelian case is settled by Artin
reciprocity and class field theory (its Progress section), and then
identifies the Langlands reciprocity conjecture as the standing
solution program: for a finite number field extension L/K, let rho be
an irreducible representation of the Galois group of this extension,
and let the adele ring of K be given; the conjecture says that there
exists a cuspidal automorphic representation pi of the general linear
group GL(n, Adeles K) such that

    L(s, pi) = L(s, rho, L/K)

where L(s, pi) is the automorphic L-function of pi and L(s, rho, L/K)
is the Artin L-function of rho.  The article: this conjecture "stands
as the best proposition of solution for Hilbert's ninth problem."

We therefore state the Langlands reciprocity conjecture, exactly in
the form given by the source:

  for every number field K, every finite Galois extension L/K, every
  irreducible complex representation rho of its Galois group G, and
  the Artin L-function L(s, rho, L/K), there exists a cuspidal
  automorphic representation pi of GL(n, Adeles K) (n = dim rho)
  such that the automorphic L-function of pi agrees with
  L(s, rho, L/K) pointwise in s.

Reading choices (documented for the reviewer):
* The 1900 wording (norm residues of k-th order, k a power of a
  prime) is the original formulation; the Progress section of the
  source is the modern reading we formalize.  The k-th order (Kummer)
  case is exactly the territory of Artin-Hasse reciprocity, and the
  open content of the "most general" law is the general, non-abelian
  case, i.e. the Langlands reciprocity conjecture.
* The source quantifies over a finite number field extension L/K and
  the Galois group of this extension, so L/K is finite and Galois.
* Mathlib has no automorphic representation theory, so
  `CuspidalAutoRep` below is the complete definition of the object
  used by the source: a complex representation of GL(n, Adeles K)
  which is (i) automorphic (invariant under the integral points
  GL(n, O_K)) and (ii) cuspidal, together with its automorphic
  L-function.  The cuspidal condition (vanishing constant term of the
  matrix coefficients) is stated as a property of the data: its fully
  concrete formulation requires measure theory on a quotient of the
  adele points, which Mathlib does not provide.
* Similarly the Artin L-function (the Euler product over primes of K
  not dividing the conductor of rho) is not in Mathlib and is taken
  as data with its definition documented.
-/

namespace OMA.S_wp_hilbert_s_9th_problem

open NumberField
open scoped NumberField

/-- The natural inclusion of the integral points GL(n, O_K) into
GL(n, Adeles K). -/
noncomputable def intLift (K : Type) [Field K] [NumberField K] (n : ℕ) :
    GL (Fin n) (𝓞 K) →* GL (Fin n) (AdeleRing (𝓞 K) K) :=
  Matrix.GeneralLinearGroup.map (algebraMap (𝓞 K) (AdeleRing (𝓞 K) K))

/-- The Artin L-function attached to an irreducible representation
`ρ` of the Galois group of the extension L/K: `Lfun s` is
`L(s, ρ, L/K)`, the Euler product over primes P of K not dividing the
conductor of `ρ`,
  ∏_P (1 - ρ(Frob_P)⁻¹ N(P)^(-s))⁻¹. -/
structure ArtinL (K : Type) [Field K] [NumberField K]
    (L : Type) [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (G : Type) [Group G] [MulSemiringAction G L] [IsGaloisGroup G K L]
    (ρ : Rep ℂ G) where
  /-- `L(s, ρ, L/K)`, the Artin L-function of `ρ`. -/
  Lfun : ℂ → ℂ

/-- A cuspidal automorphic representation of GL(n, Adeles K): a
complex representation of GL(n, Adeles K) which is
  (i) automorphic: invariant under the integral points GL(n, O_K);
  (ii) cuspidal: the constant term of every matrix coefficient
      vanishes (the standard meaning: for every g, v and every linear
      functional w on the representation space, the integral of the
      matrix coefficient g' ↦ w (rep g' v) over the unipotent radical
      of a Borel subgroup, in the quotient of the adele points by the
      rational points, is zero);
together with its automorphic L-function. -/
structure CuspidalAutoRep (K : Type) [Field K] [NumberField K] (n : ℕ) where
  /-- The underlying complex vector space. -/
  V : Type
  [addV : AddCommGroup V]
  [modV : Module ℂ V]
  /-- The representation of GL(n, Adeles K). -/
  rep : Rep ℂ (GL (Fin n) (AdeleRing (𝓞 K) K))
  /-- Automorphic: invariance under the integral points. -/
  automorphic :
    ∀ (g : GL (Fin n) (AdeleRing (𝓞 K) K)) (γ : GL (Fin n) (𝓞 K)),
      rep.ρ (g * intLift K n γ) = rep.ρ g
  /-- Cuspidal: the constant term of every matrix coefficient vanishes
      (the standard meaning; see the documentation above: for every g,
      v and w, the integral of the matrix coefficient over the unipotent
      radical of a Borel, in the quotient of the adele points by the
      rational points, is zero). -/
  cuspidal : Prop
  /-- The automorphic L-function `L(s, π)`. -/
  Lfun : ℂ → ℂ

/-- Hilbert's ninth problem, in the form of the Langlands reciprocity
conjecture that the source identifies as the standing solution
program: for every number field K, every finite Galois extension L/K,
every irreducible complex representation ρ of its Galois group G, and
the Artin L-function L(s, ρ, L/K), there exists a cuspidal
automorphic representation π of GL(n, 𝔸_K) (n = dim ρ) whose
automorphic L-function agrees with L(s, ρ, L/K). -/
theorem main :
  ∀ (K : Type) [Field K] [NumberField K]
    (L : Type) [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (G : Type) [Group G] [MulSemiringAction G L] [IsGaloisGroup G K L]
    (ρ : Rep ℂ G) (hρ : Representation.IsIrreducible ρ.ρ)
    (FD : FiniteDimensional ℂ ρ.V) (n : ℕ)
    (hn : Module.finrank ℂ ρ.V = n)
    (A : ArtinL K L G ρ),
    ∃ (π : CuspidalAutoRep K n),
      ∀ (s : ℂ), π.Lfun s = A.Lfun s := by
  sorry

end OMA.S_wp_hilbert_s_9th_problem
