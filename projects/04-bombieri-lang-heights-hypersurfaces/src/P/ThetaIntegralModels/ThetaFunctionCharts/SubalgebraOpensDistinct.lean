module
public import P.ThetaIntegralModels.ThetaFunctionCharts.SubalgebraOpens
public import P.ThetaIntegralModels.ThetaConstants.ProdCexpIdentity
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open Arithmetic.MatrixConditionSubmonoidSingleData

theorem uEqZero_14 {K κ L : Type} [Field K] [Fintype κ] (v : L → κ → K)
    (hspanImpl : Submodule.span K (Set.range v) = ⊤) :
    ∃ γ : κ → L, ∀ u : κ → K, ∑ j, u j • v (γ j) = 0 → u = 0 := by
  classical
  obtain ⟨t, ht, htsImpl, hti⟩ := exists_linearIndependent K (Set.range v)
  let B := Module.Basis.mk hti (by rw [Subtype.range_coe, htsImpl, hspanImpl])
  let _ := FiniteDimensional.fintypeBasisIndex B
  have hcard : Fintype.card κ = Fintype.card t := by
    rw [← Module.finrank_eq_card_basis B, Module.finrank_fintype_fun_eq_card]
  let e : κ ≃ t := Fintype.equivOfCardEq hcard
  choose γ hγ using fun j => ht (e j).2
  refine ⟨γ, fun u hu => funext fun j => Fintype.linearIndependent_iff.1 (hti.comp e e.injective) u ?_ j⟩
  simpa only [Function.comp_apply, ← hγ] using hu

theorem sumDistinct_19 {K κ L : Type} [Field K] [Fintype κ] (v : L → κ → K)
    (hspanImpl : Submodule.span K (Set.range v) ≠ ⊤) :
    ∃ a : κ → K, a ≠ 0 ∧ ∀ l, ∑ i, a i * v l i = 0 := by
  classical
  obtain ⟨f, rEqZero, hf⟩ :=
    Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 hspanImpl) inferInstance
  let a : κ → K := fun i => f fun j => if i = j then 1 else 0
  have hfaImpl : ∀ u : κ → K, f u = ∑ i, a i * u i := fun u => by
    rw [LinearMap.pi_apply_eq_sum_univ f u]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]
  refine ⟨a, fun ha0 => rEqZero (LinearMap.ext fun u => ?_), fun l => ?_⟩
  · rw [hfaImpl u, ha0]
    simp
  · rw [← hfaImpl]
    have hm : f (v l) ∈ (Submodule.span K (Set.range v)).map f :=
      Submodule.mem_map_of_mem (Submodule.subset_span ⟨l, rfl⟩)
    rwa [hf, Submodule.mem_bot] at hm

theorem subalgebraOpensNeSum {κ L : Type} [Fintype κ] (w : κ → L → subalgebraOpens g)
    (h : ∀ y : opensInProof g, ∃ c : κ → ℂ, c ≠ 0 ∧ ∀ l, ∑ i, c i * (w i l).1 y = 0) :
    ∃ q : κ → subalgebraOpens g, q ≠ 0 ∧ ∀ l, ∑ i, q i * w i l = 0 := by
  classical
  have inj : Function.Injective (algebraMap (subalgebraOpens g) (FractionRing (subalgebraOpens g))) :=
    IsFractionRing.injective _ _
  by_cases hspanImpl : Submodule.span (FractionRing (subalgebraOpens g))
      (Set.range fun l i => algebraMap (subalgebraOpens g) (FractionRing (subalgebraOpens g)) (w i l)) = ⊤
  · exfalso
    obtain ⟨γ, hγ⟩ := uEqZero_14 _ hspanImpl
    let A : Matrix κ κ (subalgebraOpens g) := Matrix.of fun i j => w i (γ j)
    have hA : A.det ≠ 0 := by
      intro h0
      obtain ⟨u, hu0, hYMembership⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
      have hsum : ∑ j, algebraMap (subalgebraOpens g) (FractionRing (subalgebraOpens g)) (u j) •
          (fun i => algebraMap (subalgebraOpens g) (FractionRing (subalgebraOpens g)) (w i (γ j))) = 0 := by
        funext i
        have hi := congrArg (algebraMap (subalgebraOpens g) (FractionRing (subalgebraOpens g))) (congrFun hYMembership i)
        simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, Pi.zero_apply, map_sum, map_mul,
          map_zero] at hi
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        rw [← hi]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      have hu := hγ _ hsum
      refine hu0 (funext fun j => inj ?_)
      rw [Pi.zero_apply, map_zero]
      exact congrFun hu j
    obtain ⟨y, hy⟩ : ∃ y : opensInProof g, A.det.1 y ≠ 0 := by
      by_contra hno
      push Not at hno
      refine hA (Subtype.ext ?_)
      funext y
      rw [hno y]
      rfl
    obtain ⟨c, hc, hclImpl⟩ := h y
    have hdetImpl : (A.map fun f => f.1 y).det = 0 := by
      refine Matrix.exists_vecMul_eq_zero_iff.1 ⟨c, hc, funext fun j => ?_⟩
      simpa [Matrix.vecMul, dotProduct, A] using hclImpl (γ j)
    have hy' : A.det.1 y = (A.map fun f => f.1 y).det := by
      have := AlgHom.map_det (subalgebraInProof_12.valueImpl y) A
      rw [AlgHom.mapMatrix_apply] at this
      exact this
    exact hy (hy'.trans hdetImpl)
  · obtain ⟨a, ha, hrel⟩ := sumDistinct_19 _ hspanImpl
    have hEvalIdentity_2 : ∀ l, ∑ i, a i * algebraMap (subalgebraOpens g) (FractionRing (subalgebraOpens g)) (w i l) = 0 := hrel
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (subalgebraOpens g)) Finset.univ a
    choose q hq using fun i => hb i (Finset.mem_univ i)
    have hb0Impl : algebraMap (subalgebraOpens g) (FractionRing (subalgebraOpens g)) (b : subalgebraOpens g) ≠ 0 :=
      (map_ne_zero_iff _ inj).2 (nonZeroDivisors.coe_ne_zero b)
    refine ⟨q, fun hq0Impl => ha (funext fun i => ?_), fun l => inj ?_⟩
    · have hDegreeOfNeZero := hq i
      rw [hq0Impl, Pi.zero_apply, map_zero, Algebra.smul_def] at hDegreeOfNeZero
      exact (mul_eq_zero.1 hDegreeOfNeZero.symm).resolve_left hb0Impl
    · rw [map_sum, map_zero]
      simp only [map_mul, hq, Algebra.smul_def, mul_assoc]
      rw [← Finset.mul_sum, hEvalIdentity_2 l, mul_zero]

theorem foldrEqSubalgebraOpens {κ : Type} [Fintype κ] (l : List (Fin g)) (a : κ → subalgebraOpens g)
    (G : κ → subalgebraOpens_11 g) :
    l.foldr (fun j G => derivationSubalgebraOpens j G) (∑ i, subalgebraOpens_12 g (a i) * G i) =
      ∑ i, subalgebraOpens_12 g (a i) * l.foldr (fun j G => derivationSubalgebraOpens j G) (G i) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [List.foldr_cons, ih, map_sum, Derivation.leibniz, subalgebraOpensEqZero_2, mul_zero,
      add_zero, smul_eq_mul]

theorem valueEqZero_1078 {G : subalgebraOpens_11 g} {y : arithmeticAbelianHeights_4 g → ℂ}
    (hG : ∀ x : opensInProof_3 g, (fun s => x.1 (.inl s)) = y → G.1 x = 0) (j : Fin g) (x : opensInProof_3 g)
    (hx : (fun s => x.1 (.inl s)) = y) : (derivationSubalgebraOpens j G).1 x = 0 := by
  have hl : ∀ t : ℂ, (fun s => (x.1 + t • Pi.single (.inr (some j)) 1 : arithmeticAbelianHeights_35 g → ℂ) (.inl s)) =
      fun s => x.1 (.inl s) := fun t => funext fun s => by simp
  have hmem : ∀ t : ℂ, x.1 + t • Pi.single (.inr (some j)) 1 ∈ opensInProof_3 g := fun t => by
    show (fun s => (x.1 + t • Pi.single (.inr (some j)) 1 : arithmeticAbelianHeights_35 g → ℂ) (.inl s)) ∈ opensInProof g
    rw [hl]
    exact x.2
  have hD : (subalgebraInProof_12.derivationAdicCompletion (opensInProof_3 g) (Pi.single (.inr (some j)) 1) G).1 x = 0 := by
    refine subalgebraInProof_12.subalgebraEqD _ G (F := subalgebraInProof_12.castSuccEqLast G)
      (fun z => (subalgebraInProof_12.subalgebraIdentity G z).symm) x ?_
    have hc : (fun t : ℂ => subalgebraInProof_12.castSuccEqLast G (x.1 + t • Pi.single (.inr (some j)) 1)) = fun _ => 0 := by
      funext t
      rw [show x.1 + t • Pi.single (.inr (some j)) 1 = (⟨_, hmem t⟩ : opensInProof_3 g).1 from rfl,
        subalgebraInProof_12.subalgebraIdentity]
      refine hG _ ?_
      rw [← hx]
      exact hl t
    rw [hc]
    exact hasDerivAt_const _ _
  show (2 * Real.pi * I : ℂ)⁻¹ * (subalgebraInProof_12.derivationAdicCompletion (opensInProof_3 g) (Pi.single (.inr (some j)) 1) G).1 x = 0
  rw [hD, mul_zero]

theorem subalgebraEqInr_2 {M m : ℕ} (β : Fin m → CharZeroDerivationRankGermData g M) (x : opensInProof_3 g) :
    subalgebraInProof_12.valueImpl x (∏ j, subalgebraOpens_2 M (β j)) = x.1 (.inr none) ^ m *
      ∏ j, prodCexp 0 M (matrixInProof_68 fun t => x.1 (.inl t)) ((1 : ℂ) • fun k => x.1 (.inr (some k)))
        (β j) := by
  have hθ : ∀ c : CharZeroDerivationRankGermData g M, subalgebraInProof_12.valueImpl x (subalgebraOpens_2 M c) = x.1 (.inr none) *
      prodCexp 0 M (matrixInProof_68 fun t => x.1 (.inl t)) ((1 : ℂ) • fun k => x.1 (.inr (some k))) c :=
    fun _ => rfl
  rw [map_prod]
  simp only [hθ]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem subalgebraOpensDistinct {M m : ℕ} (hM : 0 < M) (hm : 0 < m) {κ : Type} [Fintype κ]
    (hκ : (m * M ^ 2) ^ g < Fintype.card κ) (β : κ → Fin m → CharZeroDerivationRankGermData g M) :
    ∃ q : κ → subalgebraOpens g, q ≠ 0 ∧ ∑ i, subalgebraOpens_12 g (q i) * ∏ j, subalgebraOpens_2 M (β i j) = 0 := by
  classical
  have hzeroImpl : ∀ (a : κ → subalgebraOpens g) (l : List (Fin g)),
      subalgebraOpens_23 g (l.foldr (fun j G => derivationSubalgebraOpens j G)
        (∑ i, subalgebraOpens_12 g (a i) * ∏ j, subalgebraOpens_2 M (β i j))) =
        ∑ i, a i * subalgebraOpens_23 g (l.foldr (fun j G => derivationSubalgebraOpens j G) (∏ j, subalgebraOpens_2 M (β i j))) := by
    intro a l
    rw [foldrEqSubalgebraOpens, map_sum]
    simp only [map_mul, subalgebraOpensEqF]
  have hptImpl : ∀ y : opensInProof g, ∃ c : κ → ℂ, c ≠ 0 ∧ ∀ l : List (Fin g), ∑ i, c i *
      (subalgebraOpens_23 g (l.foldr (fun j G => derivationSubalgebraOpens j G) (∏ j, subalgebraOpens_2 M (β i j)))).1 y = 0 := by
    intro y
    have hτ : SiegelImpl (matrixInProof_68 y.1) := y.2
    choose lc hlc using fun i => prodCexpIdentity_3 hM hm hτ (β i)
    have hDepPos_3 : ¬ LinearIndependent ℂ lc := by
      intro hli
      have h1 := hli.fintype_card_le_finrank
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h1
      omega
    obtain ⟨c, hc, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.1 hDepPos_3
    have hcu : ∀ u, ∑ i, c i * lc i u = 0 := fun u => by
      simpa [Finset.sum_apply] using congrFun hc u
    refine ⟨c, fun h => hi₀ (by simp [h]), fun l => ?_⟩
    have hH : ∀ x : opensInProof_3 g, (fun s => x.1 (.inl s)) = y.1 →
        (∑ i, subalgebraOpens_12 g (algebraMap ℂ (subalgebraOpens g) (c i)) * ∏ j, subalgebraOpens_2 M (β i j)).1 x = 0 := by
      intro x hx
      have hvImpl : ∀ G : subalgebraOpens_11 g, G.1 x = subalgebraInProof_12.valueImpl x G := fun _ => rfl
      have ha : ∀ i, subalgebraInProof_12.valueImpl x (subalgebraOpens_12 g (algebraMap ℂ (subalgebraOpens g) (c i))) = c i := fun _ => rfl
      rw [hvImpl, map_sum]
      simp only [map_mul, ha, subalgebraEqInr_2]
      rw [hx]
      simp only [hlc, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun u _ => ?_
      have h2 := congrArg (fun s => x.1 (.inr none) ^ m * s *
        prodCexp_3 0 (m * M) ((m : ℂ)⁻¹ • matrixInProof_68 y.1) (fun j => ((u j : ℕ) : ℝ) / M)
          ((1 : ℂ) • fun k => x.1 (.inr (some k)))) (hcu u)
      simp only [zero_mul, mul_zero, Finset.mul_sum, Finset.sum_mul] at h2
      rw [← h2]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hD : ∀ l : List (Fin g), ∀ x : opensInProof_3 g, (fun s => x.1 (.inl s)) = y.1 →
        (l.foldr (fun j G => derivationSubalgebraOpens j G)
          (∑ i, subalgebraOpens_12 g (algebraMap ℂ (subalgebraOpens g) (c i)) * ∏ j, subalgebraOpens_2 M (β i j))).1 x = 0 := by
      intro l
      induction l with
      | nil => exact hH
      | cons j l ih => exact valueEqZero_1078 ih j
    have h1 : (subalgebraOpens_23 g (l.foldr (fun j G => derivationSubalgebraOpens j G)
        (∑ i, subalgebraOpens_12 g (algebraMap ℂ (subalgebraOpens g) (c i)) * ∏ j, subalgebraOpens_2 M (β i j)))).1 y = 0 :=
      hD l ⟨Sum.elim y.1 fun t => t.elim (y.1 none) fun _ => 0, y.2⟩ rfl
    have hvImpl : ∀ G : subalgebraOpens g, G.1 y = subalgebraInProof_12.valueImpl y G := fun _ => rfl
    rw [hzeroImpl, hvImpl, map_sum] at h1
    simp only [map_mul, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] at h1
    exact h1
  obtain ⟨q, hq0Impl, hq⟩ := subalgebraOpensNeSum _ hptImpl
  refine ⟨q, hq0Impl, fEqZero_10 (m := m) ?_ fun l => ?_⟩
  · intro x x' hxx'
    have hl : (fun s => x.1 (.inl s)) = fun s => x'.1 (.inl s) := funext fun s => hxx' _ (by simp)
    have hz : (fun k => x.1 (.inr (some k))) = fun k => x'.1 (.inr (some k)) :=
      funext fun k => hxx' _ (by simp)
    have hvImpl : ∀ (z : opensInProof_3 g) (G : subalgebraOpens_11 g), G.1 z = subalgebraInProof_12.valueImpl z G := fun _ _ => rfl
    have hb : ∀ (z : opensInProof_3 g) (G : subalgebraOpens g),
        subalgebraInProof_12.valueImpl z (subalgebraOpens_12 g G) = subalgebraInProof_12.castSuccEqLast G fun s => z.1 (.inl s) :=
      fun z G => (subalgebraInProof_12.subalgebraIdentity G ⟨_, z.2⟩).symm
    rw [hvImpl x, hvImpl x', map_sum, map_sum]
    simp only [map_mul, hb, subalgebraEqInr_2]
    rw [hl, hz, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  · rw [hzeroImpl]
    exact hq l

end Arithmetic.AbelianHeights
