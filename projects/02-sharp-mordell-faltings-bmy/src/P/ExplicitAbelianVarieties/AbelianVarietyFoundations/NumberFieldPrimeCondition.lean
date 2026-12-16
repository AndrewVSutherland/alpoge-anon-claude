import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.Valuation.Integral

namespace ExplicitBounds.GroundNumberFieldCondition

section Jacobian
variable {Ω : Type} [Field Ω]

def subgroupRingAut_3 (S : Set Ω) : Subgroup (RingAut Ω) where
  carrier := {g | ∀ z ∈ S, g z = z}
  one_mem' _ _ := rfl
  mul_mem' {a b} ha hb z hz := by
    show a (b z) = z
    rw [hb z hz, ha z hz]
  inv_mem' {a} ha z hz := by
    show a.symm z = z
    rw [RingEquiv.symm_apply_eq, ha z hz]

end Jacobian

abbrev algebraicClosureInProof := AlgebraicClosure ℚ

abbrev intermediateFieldAlgebraicClosure_2 := IntermediateField ℚ algebraicClosureInProof

noncomputable abbrev algebraicClosureInProof_2 (k : intermediateFieldAlgebraicClosure_2) := subgroupRingAut_3 (k : Set algebraicClosureInProof)

def ExplicitBoundsCondition_4 {p : ℕ} [Fact p.Prime] (e : algebraicClosureInProof →+* PadicAlgCl p) (q : ℕ)
    (g : RingAut algebraicClosureInProof) : Prop :=
  ∀ z, ‖e z‖ ≤ 1 → ‖e (g z - z ^ q)‖ < 1

def PrimeAlgebraicClosureCondition (m : ℕ) (g : RingAut algebraicClosureInProof) : Prop :=
  ∃ (p : ℕ) (_ : Fact p.Prime) (e : algebraicClosureInProof →+* PadicAlgCl p), m < p ∧ ExplicitBoundsCondition_4 e 1 g

def AlgebraicClosureCondition_3 {k : intermediateFieldAlgebraicClosure_2} (N : Subgroup (algebraicClosureInProof_2 k)) : Prop :=
  ∃ S : Finset algebraicClosureInProof, ∀ g : algebraicClosureInProof_2 k, (∀ z ∈ S, g.1 z = z) → g ∈ N

end ExplicitBounds.GroundNumberFieldCondition

namespace ExplicitBounds.GroundNumberFieldCondition

section primeAlgebraicNumbers
variable (k : Type) [Field k] (p : ℕ) [Fact p.Prime]

def PadicAlgClCondition_3 : Prop :=
  ∀ (ι : k →+* PadicAlgCl p) (z : k), z ≠ 0 → ∃ m : ℤ, ‖ι z‖ = (p : ℝ) ^ m

end primeAlgebraicNumbers

end ExplicitBounds.GroundNumberFieldCondition

namespace ExplicitBounds.GroundNumberFieldCondition

open Filter

theorem normLeOneInProof_4 {F : Type*} [NormedField F] [IsUltrametricDist F] {x : F}
    (hx : IsIntegral ℤ x) : ‖x‖ ≤ 1 := by
  have := (Valuation.integer.integers (NormedField.valuation (K := F))).mem_of_integral
    (hx.tower_top)
  exact_mod_cast (Valuation.mem_integer_iff _ _).1 this

theorem padicAlgClEqOne_4 (p : ℕ) [hp : Fact p.Prime] {d : ℤ} (h0 : d ≠ 0)
    (h : d.natAbs < p) :
    ‖(d : PadicAlgCl p)‖ = 1 := by
  rw [← map_intCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap',
    Padic.norm_intCast_eq_one_iff, Int.isCoprime_iff_gcd_eq_one]
  exact ((Nat.Prime.coprime_iff_not_dvd hp.out).2
    (Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.2 h0) h)).symm

theorem normLeOneInProof_20 {M : Type} [Field M] [NumberField M] (z : M) :
    ∀ᶠ m in atTop, ∀ (q : ℕ) [Fact q.Prime], m < q → ∀ ι : M →+* PadicAlgCl q, ‖ι z‖ ≤ 1 := by
  have hz : IsAlgebraic ℤ z :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ M).2 (Algebra.IsAlgebraic.isAlgebraic z)
  obtain ⟨d, hd, hi⟩ := hz.exists_integral_multiple
  filter_upwards [eventually_ge_atTop d.natAbs] with m hm q _ hq ι
  have := normLeOneInProof_4 (hi.map ι.toIntAlgHom)
  rw [map_zsmul, zsmul_eq_mul, norm_mul, padicAlgClEqOne_4 q hd (by
    omega), one_mul] at this
  exact this

end ExplicitBounds.GroundNumberFieldCondition

namespace ExplicitBounds.GroundNumberFieldCondition

variable {p : ℕ} [Fact p.Prime]

instance instIsAlgClosureAlgebraicClosure : IsAlgClosure ℚ algebraicClosureInProof := by
  convert AlgebraicClosure.instIsAlgClosure ℚ
  all_goals first | rfl | exact Subsingleton.elim _ _

instance instIsGaloisAlgebraicClosure : IsGalois ℚ algebraicClosureInProof := IsAlgClosure.isGalois ℚ algebraicClosureInProof

noncomputable def ringAutAlgebraicClosure : RingAut algebraicClosureInProof →* (algebraicClosureInProof ≃ₐ[ℚ] algebraicClosureInProof) where
  toFun g := { g with commutes' := fun q => by simp }
  map_one' := rfl
  map_mul' _ _ := rfl

theorem algebraicClosureIdentity_6 (S : Finset algebraicClosureInProof) :
    ∃ (L : intermediateFieldAlgebraicClosure_2) (_ : FiniteDimensional ℚ L)
    (r : RingAut algebraicClosureInProof →* (L ≃ₐ[ℚ] L)), (∀ a ∈ S, a ∈ L) ∧ ∀ g (y : L),
      (r g y : algebraicClosureInProof) = g y := by
  let L := FiniteGaloisIntermediateField.adjoin ℚ (S : Set algebraicClosureInProof)
  have : Normal ℚ L.toIntermediateField := L.isGalois.to_normal
  exact ⟨L.toIntermediateField, inferInstance,
    (AlgEquiv.restrictNormalHom L).comp ringAutAlgebraicClosure,
    fun a ha => FiniteGaloisIntermediateField.subset_adjoin ℚ (S : Set algebraicClosureInProof) ha,
    fun g y => AlgEquiv.restrictNormalHom_apply _ _ y⟩

theorem powEqA_4 (S : Finset algebraicClosureInProof) (g : RingAut algebraicClosureInProof) :
    ∃ n ≠ 0, ∀ a ∈ S, (g ^ n) a = a := by
  obtain ⟨L, _, r, hS, hr⟩ := algebraicClosureIdentity_6 S
  refine ⟨Nat.card (L ≃ₐ[ℚ] L), Nat.card_pos.ne', fun a ha => ?_⟩
  have := hr (g ^ Nat.card (L ≃ₐ[ℚ] L)) ⟨a, hS a ha⟩
  rw [map_pow, pow_card_eq_one'] at this
  exact this.symm

end ExplicitBounds.GroundNumberFieldCondition

namespace ExplicitBounds.GroundNumberFieldCondition

open NumberField Module IntermediateField

noncomputable def algebraicClosureInProof_10 (k : intermediateFieldAlgebraicClosure_2) :
    algebraicClosureInProof_2 k →* (algebraicClosureInProof ≃ₐ[ℚ] algebraicClosureInProof) where
  toFun g := { g.1 with commutes' := fun q => by simp }
  map_one' := rfl
  map_mul' _ _ := rfl

theorem injectiveAlgebraicClosure_2 (k : intermediateFieldAlgebraicClosure_2) :
    Function.Injective (algebraicClosureInProof_10 k) := fun _ _ h =>
  Subtype.ext (RingEquiv.ext fun z => DFunLike.congr_fun h z)

theorem algebraicClosureEqFixingSubgroup (k : intermediateFieldAlgebraicClosure_2) :
    (algebraicClosureInProof_10 k).range = k.fixingSubgroup := by
  ext f
  rw [IntermediateField.mem_fixingSubgroup_iff]
  exact ⟨fun ⟨g, hg⟩ x hx => hg ▸ g.2 x hx, fun h => ⟨⟨f.toRingEquiv, h⟩, rfl⟩⟩

theorem fixedFieldEqAlgebraicClosure {k : intermediateFieldAlgebraicClosure_2} [NumberField k]
    {N : Subgroup (algebraicClosureInProof_2 k)} (hN : AlgebraicClosureCondition_3 N) :
    (fixedField (N.map (algebraicClosureInProof_10 k))).fixingSubgroup = N.map
      (algebraicClosureInProof_10 k) := by
  have : IsAlgClosure ℚ algebraicClosureInProof := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ algebraicClosureInProof := IsAlgClosure.isGalois ℚ algebraicClosureInProof
  obtain ⟨S, hS⟩ := hN
  have : FiniteDimensional ℚ (adjoin ℚ (S : Set algebraicClosureInProof)) :=
    finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have h1 : (k ⊔ adjoin ℚ (S : Set algebraicClosureInProof)).fixingSubgroup ≤ N.map (algebraicClosureInProof_10 k) := by
    intro f hf
    rw [IntermediateField.mem_fixingSubgroup_iff] at hf
    exact ⟨⟨f.toRingEquiv, fun x hx => hf x (le_sup_left (a := k) hx)⟩,
      hS _ fun z hz => hf z (le_sup_right (a := k) (subset_adjoin ℚ _ hz)), rfl⟩
  exact InfiniteGalois.fixingSubgroup_fixedField ⟨N.map (algebraicClosureInProof_10 k),
    Subgroup.isClosed_of_isOpen _
    (Subgroup.isOpen_mono h1 (IntermediateField.fixingSubgroup_isOpen _))⟩

end ExplicitBounds.GroundNumberFieldCondition

namespace ExplicitBounds.GroundNumberFieldCondition

def NumberFieldPrimeCondition_23 : Prop :=
  ∀ (k : intermediateFieldAlgebraicClosure_2) [NumberField k] (p : ℕ) [Fact p.Prime] (e : algebraicClosureInProof →+* PadicAlgCl p)
    (z : algebraicClosureInProof),
    (∀ g : algebraicClosureInProof_2 k, ExplicitBoundsCondition_4 e 1 g.1 → g.1 z = z) → ∃ w : k, ‖e z‖ = ‖e w‖

end ExplicitBounds.GroundNumberFieldCondition

namespace ExplicitBounds.GroundNumberFieldCondition

open NumberField Module IntermediateField

theorem finrankBound_42 (k : Type) [Field k] [NumberField k] :
    finrank ℚ (normalClosure ℚ k algebraicClosureInProof) ≤ finrank ℚ k ^ finrank ℚ k := by
  classical
  have key : ∀ s : Finset (k →ₐ[ℚ] algebraicClosureInProof),
      finrank ℚ (⨆ f ∈ s, f.fieldRange : intermediateFieldAlgebraicClosure_2) ≤ finrank ℚ k ^ s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [show (⨆ f ∈ (∅ : Finset (k →ₐ[ℚ] algebraicClosureInProof)), f.fieldRange : intermediateFieldAlgebraicClosure_2) = ⊥ by simp]
      simp
    | insert f s hf ih =>
      rw [Finset.iSup_insert, Finset.card_insert_of_notMem hf, pow_succ']
      refine (finrank_sup_le _ _).trans (Nat.mul_le_mul (le_of_eq ?_) ih)
      exact (AlgEquiv.ofInjectiveField f).toLinearEquiv.finrank_eq.symm
  have := key Finset.univ
  rw [Finset.card_univ, AlgHom.card] at this
  rwa [show normalClosure ℚ k algebraicClosureInProof = ⨆ f ∈ (Finset.univ : Finset (k →ₐ[ℚ] algebraicClosureInProof)),
    f.fieldRange by
    simp [normalClosure_def]]

end ExplicitBounds.GroundNumberFieldCondition

namespace ExplicitBounds.GroundNumberFieldCondition

open Filter

theorem zMemK (k : intermediateFieldAlgebraicClosure_2) {z : algebraicClosureInProof} (h : ∀ g : algebraicClosureInProof_2 k,
    g.1 z = z) : z ∈ k := by
  have : IsAlgClosure ℚ algebraicClosureInProof := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ algebraicClosureInProof := IsAlgClosure.isGalois ℚ algebraicClosureInProof
  rw [← InfiniteGalois.fixedField_fixingSubgroup k, IntermediateField.mem_fixedField_iff]
  intro f hf
  exact h ⟨f.toRingEquiv, (IntermediateField.mem_fixingSubgroup_iff _ _).1 hf⟩

end ExplicitBounds.GroundNumberFieldCondition
