import Mathlib

universe fjU

/-!
# Bost conjecture: the ℓ¹ assembly map is an isomorphism

Source: https://en.wikipedia.org/wiki/Farrell–Jones_conjecture#Bost_conjecture
Credit: @<your GitHub handle>

## The source

The Bost conjecture (named for Jean-Benoît Bost) states that the assembly
map
H_∗^G(E_FIN(G), K^top_{ℓ¹}) → H_∗^G({⋅}, K^top_{ℓ¹}) = K_∗(ℓ¹(G))
is an isomorphism, for a countable discrete group G: H^G_∗ is an
equivariant (topological) K-homology theory, E_FIN(G) is the classifying
space for proper actions of G, and ℓ¹(G) is the ℓ¹ group algebra, the
Banach algebra of ℓ¹-summable functions on G. The ring homomorphism
ℓ¹(G) → C^r(G) induces maps in K-theory K_∗(ℓ¹(G)) → K_∗(C^r(G));
composing the assembly map with this homomorphism gives exactly the
assembly map occurring in the Baum–Connes conjecture. That composition is
context in the source, not part of the claim, so it is not in main.

## Formalization notes

Mathlib provides groups, countability, CW complexes (RelCWComplex), the
group algebra (MonoidAlgebra), normed rings and normed algebras, complete
spaces, algebra and continuous-algebra homomorphisms, DenseRange, the
stabilizer of a point in a group action, and ContractibleSpace. It does
not provide an ℓ¹ norm on group algebras, ℓ¹ group algebras, topological
K-theory, or classifying spaces for families of subgroups, so the missing
notions are defined below in exactly the sense the source uses them:
* l1Norm: the ℓ¹ norm on the algebraic group algebra ℂ[G] (the sum of
  the moduli of the coefficients).
* IsL1GroupAlgebra G A: A is the ℓ¹ completion of ℂ[G] — the canonical
  ℂ-algebra map j : ℂ[G] → A is contractive for the ℓ¹ norm and has
  dense image, and every contractive ℂ-algebra homomorphism from ℂ[G]
  to a complete normed ℂ-algebra extends uniquely over j. This is the
  Banach algebra ℓ¹(G) of the source.
* IsModelForProperActions G X: the source's model for E_FIN(G) (the
  classifying space for proper actions): a G-CW complex whose isotropy
  groups are finite and whose fixed point set is contractible for every
  finite subgroup of G.
* IsGMap: a continuous G-equivariant map of G-spaces.
* EquivariantKTheory: the source's equivariant (topological) K-theory
  K^top_{ℓ¹}: to every G-space X it assigns abelian groups H_n(X), to
  every G-map f : X → Y a group homomorphism H_n(f), functorially.
* L1KTopContext: the situation of the source for a group G and its ℓ¹
  group algebra A: a theory whose value at a point is the topological
  K-theory K_n(A) of A. Topological K-theory is not in Mathlib, so the
  family of K-groups is taken as data; the conjecture's conclusion does
  not depend on this choice.
* IsIso: a bijective map (the source's isomorphism on K-theory; the maps
  in question are group homomorphisms by construction, so bijective is
  the isomorphism).

The source's countable discrete group is an abstract (hence discrete)
group G with [Countable G].

main states the Bost conjecture with the source's quantifier structure:
every countable group G, every Banach ℂ-algebra A that is the ℓ¹
completion of ℂ[G], every model X for E_FIN(G), every such theory whose
value at a point is K_∗(A), and every degree n.
-/

namespace OMA.S_wp_bost_conjecture

open Set

/-- The ℓ¹ norm on the algebraic group algebra ℂ[G]: the sum of the
moduli of the coefficients. -/
noncomputable def l1Norm [Group G] (a : MonoidAlgebra ℂ G) : ℝ :=
  a.coeff.support.sum (fun g => ‖(a.coeff g : ℂ)‖)

/-- A is the ℓ¹ completion of the group algebra ℂ[G], i.e. the Banach
algebra ℓ¹(G) of the source: the canonical ℂ-algebra map
j : ℂ[G] → A is contractive for the ℓ¹ norm and has dense image, and
every contractive ℂ-algebra homomorphism from ℂ[G] to a complete normed
ℂ-algebra extends uniquely over j (the universal property of the
completion). -/
def IsL1GroupAlgebra (G : Type*) [Group G] (A : Type*)
    [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] : Prop :=
  ∃ (j : MonoidAlgebra ℂ G →ₐ[ℂ] A),
    DenseRange j ∧
    (∀ a, ‖j a‖ ≤ l1Norm a) ∧
    (∀ (B : Type*) [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
       (u : MonoidAlgebra ℂ G →ₐ[ℂ] B),
      (∀ a, ‖u a‖ ≤ l1Norm a) →
      ∃! (v : A →ₐ[ℂ] B),
        Continuous v ∧ (∀ x y, ‖v x - v y‖ ≤ ‖x - y‖) ∧ v.comp j = u)

/-- X is a G-CW complex: a CW complex (Mathlib's RelCWComplex with cell set
the whole space) on which G acts continuously and permutes the closed cells. -/
def IsGComplex (G : Type*) [Group G] (X : Type*) [TopologicalSpace X]
    [MulAction G X] : Prop :=
  ∃ _st : Topology.RelCWComplex (univ : Set X) (∅ : Set X),
    (∀ g : G, Continuous (fun x : X => g • x)) ∧
    (∀ g : G, ∀ n : ℕ,
      ∀ i : Topology.RelCWComplex.cell (univ : Set X) n,
      ∃ j : Topology.RelCWComplex.cell (univ : Set X) n,
        (fun x : X => g • x) '' Topology.RelCWComplex.closedCell (C := univ) n i =
          Topology.RelCWComplex.closedCell (C := univ) n j)

/-- A continuous G-equivariant map of G-spaces. -/
def IsGMap (G : Type*) [Group G] {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [MulAction G X] [MulAction G Y] (f : X → Y) : Prop :=
  Continuous f ∧ ∀ (g : G) (x : X), f (g • x) = g • f x

/-- A model for E_FIN(G) (the source's classifying space for proper
actions): a G-CW complex whose isotropy groups are finite and whose
fixed point set is contractible for every finite subgroup of G. -/
def IsModelForProperActions (G : Type*) [Group G] (X : Type*)
    [TopologicalSpace X] [MulAction G X] : Prop :=
  IsGComplex G X ∧
    (∀ x : X, ((MulAction.stabilizer G x) : Set G).Finite) ∧
    (∀ H : Subgroup G, ((H : Set G).Finite) →
      ContractibleSpace {x : X // ∀ h ∈ H, h • x = x})

/-- The source's equivariant (topological) K-theory K^top_{ℓ¹}: to every
G-space X it assigns abelian groups H_n(X), to every G-map f : X → Y a
group homomorphism H_n(f), functorially. -/
structure EquivariantKTheory (G : Type fjU) [Group G] where
  groups (X : Type fjU) [TopologicalSpace X] [MulAction G X] : ℕ → Type fjU
  addGroup (X : Type fjU) [TopologicalSpace X] [MulAction G X] (n : ℕ) :
    AddGroup (groups X n)
  map (X Y : Type fjU) [TopologicalSpace X] [TopologicalSpace Y]
      [MulAction G X] [MulAction G Y] (f : X → Y) (hf : IsGMap G f) (n : ℕ) :
    groups X n → groups Y n
  map_id (X : Type fjU) [TopologicalSpace X] [MulAction G X] (n : ℕ) :
    map X X (fun x => x) ⟨continuous_id, fun g _ => rfl⟩ n = id
  map_comp (X Y Z : Type fjU) [TopologicalSpace X] [TopologicalSpace Y]
      [TopologicalSpace Z] [MulAction G X] [MulAction G Y] [MulAction G Z]
      (f : X → Y) (g : Y → Z) (hf : IsGMap G f) (hg : IsGMap G g) (n : ℕ) :
    map X Z (g ∘ f) ⟨Continuous.comp hg.1 hf.1, fun a x => by
      rw [show (g ∘ f) (a • x) = g (f (a • x)) from rfl,
        hf.2 a x, hg.2 a (f x), show (g ∘ f) x = g (f x) from rfl]⟩ n =
      map Y Z g hg n ∘ map X Y f hf n

/-- The trivial G-action on a point (the one-point G-space {⋅} of the
source). -/
instance trivialMulActionPUnit {G : Type*} [Group G] : MulAction G PUnit :=
  { smul := fun _ _ => PUnit.unit, mul_smul := fun _ _ _ => rfl,
    one_smul := fun _ => rfl }

/-- The situation of the source for a group G and its ℓ¹ group algebra A:
an equivariant (topological) K-theory K^top_{ℓ¹} whose value at a point
is the topological K-theory K_n(A) of A. The family of K-groups is
data, since topological K-theory is not in Mathlib; the conjecture's
conclusion does not depend on this choice. -/
structure L1KTopContext (G : Type fjU) [Group G] [Countable G]
    (A : Type fjU) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] where
  H : EquivariantKTheory G
  K1 : ℕ → Type
  addGroupK1 : ∀ n, AddGroup (K1 n)
  pointIdent : ∀ n, Nonempty (Equiv (H.groups PUnit n) (K1 n))

/-- A bijective map (the source's isomorphism on K-theory). -/
def IsIso {α β : Type*} (f : α → β) : Prop := Function.Bijective f

/-- The Bost conjecture (source, Bost conjecture section): for a
countable (hence discrete) group G, the ℓ¹ assembly map induced by the
projection E_FIN(G) → {⋅} is an isomorphism on (equivariant)
homology, in every degree. -/
theorem main :
    ∀ (G : Type fjU) [Group G] [Countable G]
        (A : Type fjU) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
        (hA : IsL1GroupAlgebra G A)
        (X : Type fjU) [TopologicalSpace X] [MulAction G X]
        (hX : IsModelForProperActions G X) (ctx : L1KTopContext G A)
        (n : ℕ),
      IsIso (ctx.H.map X PUnit (fun _ => PUnit.unit)
        ⟨continuous_const, fun g _ => rfl⟩ n) := by
  sorry

end OMA.S_wp_bost_conjecture
