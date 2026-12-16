module
public import P.EffectiveVojtaInequality.WittTaylorExpansion.LiftCondition
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
public import P.EffectiveVojtaInequality.ModelProximityRelations.FamilyCover
public import P.EffectiveVojtaInequality.ModelProximityRelations.SupportFinitePlace

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.ModelProximityRelations
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials NumberField Module AbcStatement Height Arithmetic.V.UniformlyEncardCondition Arithmetic.V.FinitePlaceCoreTheory Arithmetic.V.WittTaylorExpansion
open Arithmetic.WittVectorMethod.Core (ModelInProof)

namespace LiftCondition_31

theorem boundedDegree {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded g P) (hg : g ≤ g') :
    Bounded g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

theorem boundedDegree_7 {σ : Type} {g g' : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : NatDegreeBoundedDegreeCondition g q)
    (hg : g ≤ g') : NatDegreeBoundedDegreeCondition g' q :=
  ⟨h.1.trans hg, fun k => boundedDegree (h.2 k) hg⟩

theorem mvPolynomialBoundedDegree_2 {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s : ℕ} {𝓜 : ModelInProof γ s Φ B}
    {g g' : ℕ} (h : CardBoundedDegreeCondition g 𝓜) (hg : g ≤ g') : CardBoundedDegreeCondition g' 𝓜 :=
  ⟨h.1.trans hg, boundedDegree h.2.1 hg, boundedDegree_7 h.2.2.1 hg, fun f => boundedDegree_7 (h.2.2.2.1 f) hg,
    fun β => boundedDegree (h.2.2.2.2 β) hg⟩

theorem boundedDegree_12 {γ ι ζ φ : Type} {𝒜 : UniformlyEncardCondition γ ι ζ φ} {g g' : ℕ} (h : BoundedDegreeCondition_2 g 𝒜) (hg : g ≤ g') :
    BoundedDegreeCondition_2 g' 𝒜 :=
  ⟨boundedDegree h.1 hg, boundedDegree_7 h.2.1 hg, fun f i => boundedDegree_7 (h.2.2.1 f i) hg,
    fun f => boundedDegree_7 (h.2.2.2 f) hg⟩

variable {G : ℕ → ℕ}

theorem addBound_105 (hG : ValuationCondition G) {g n D' φ : ℕ} (hn : n ≤ g) (hD : D' ≤ G (g + n)) (hφ : φ ≤ g) :
    D' * φ * g + 1 ≤ G^[5] g := by
  have h0 : g ≤ G^[0] g := le_rfl
  have h1 : g + n ≤ G^[1] g := hG.add_memInProof h0 (hn.trans h0)
  have h2 : D' ≤ G^[2] g := hD.trans (hG.powBoundInProof_4 h1)
  have h3 : D' * φ ≤ G^[3] g := hG.mulLeMax h2 (hG.up (hφ.trans h0) (by norm_num))
  have h4 : D' * φ * g ≤ G^[4] g := hG.mulLeMax h3 (hG.up h0 (by norm_num))
  exact hG.add_memInProof h4 (by have := hG.addLeMax 4 g; omega)

theorem degreeLeTotalDegree (hG : ValuationCondition G) {g n k a e : ℕ} (hnk : n + k ≤ g) (ha : a ≤ G^[5] g) (he : e ≤ G (g + n + k + a)) :
    e ≤ G^[7] g := by
  have h0 : g ≤ G^[0] g := le_rfl
  have h1 : g + n ≤ G^[1] g := hG.add_memInProof h0 (by omega)
  have h2 : g + n + k ≤ G^[2] g := hG.add_memInProof h1 (hG.up (show k ≤ G^[0] g by omega) (by norm_num))
  have h6Impl : g + n + k + a ≤ G^[6] g := hG.add_memInProof (hG.up h2 (by norm_num)) ha
  exact he.trans (hG.powBoundInProof_4 h6Impl)

theorem addLePow_89 (hG : ValuationCondition G) {g' a D' : ℕ} (ha : a ≤ G^[5] g') (hD : D' ≤ G^[2] g') :
    a * g' + D' + G g' ≤ G^[8] g' := by
  have h6Impl : a * g' ≤ G^[6] g' := hG.mulLeMax ha (hG.bLePow 5 g')
  have h7 : a * g' + D' ≤ G^[7] g' := hG.add_memInProof (hG.up h6Impl (by norm_num)) (hG.up hD (by norm_num))
  exact hG.add_memInProof h7 (hG.up (hG.powBoundInProof_4 (show g' ≤ G^[0] g' from le_rfl)) (by norm_num))

theorem addLePow_95 (hG : ValuationCondition G) {g' h e : ℕ} (hh : h ≤ G^[8] g') (he : e ≤ G^[7] g') :
    G h + 8 * (g' + e + G g' + 1) ≤ G^[12] g' := by
  have h8Impl : g' + e ≤ G^[8] g' := hG.add_memInProof (hG.bLePow 7 g') he
  have h9Impl : g' + e + G g' ≤ G^[9] g' :=
    hG.add_memInProof h8Impl (hG.up (hG.powBoundInProof_4 (show g' ≤ G^[0] g' from le_rfl)) (by norm_num))
  have h10Impl : g' + e + G g' + 1 ≤ G^[10] g' := hG.add_memInProof h9Impl (by have := hG.addLeMax 9 g'; omega)
  have h11Impl : 8 * (g' + e + G g' + 1) ≤ G^[11] g' :=
    hG.mulLeMax (by have := hG.addLeMax 10 g'; omega) h10Impl
  exact hG.add_memInProof (hG.up (hG.powBoundInProof_4 hh) (by norm_num)) h11Impl

end LiftCondition_31

open LiftCondition_31 in
theorem liftCondition_27 : LiftCondition_31 := by
  intro G G' hL family cover count product γ Φ B _ _ _ s 𝓜 I n k g C elimPos hcomp extInProof_2 hn hnk hExpSymNonneg
  have hG : ValuationCondition G := hL.1
  obtain ⟨D', hStalkIdealBound, hD'⟩ := family γ Φ B s 𝓜 I g elimPos hcomp extInProof_2 n hn
  set finrankEqSubmodule : ℕ := D' * Fintype.card Φ * g + 1 with cardMax_5
  have hPowEqAddBound_2 : finrankEqSubmodule ≤ G^[5] g := addBound_105 hG (by omega) hStalkIdealBound (by have := extInProof_2.1; omega)
  obtain ⟨e, hLtSuccIffIdentity_2, he⟩ := hD' k finrankEqSubmodule
  have heG : e ≤ G^[7] g := degreeLeTotalDegree hG hnk hPowEqAddBound_2 hLtSuccIffIdentity_2
  refine ⟨e, hL.le heG (by norm_num), fun 𝒞 l D p₀ d g' C' r hg' hC' hr heightLeFinrank idealSpan_48 => ?_⟩
  have hgg' : g ≤ g' := by omega
  have hcard := extInProof_2.1
  obtain ⟨hfin, hcountImpl⟩ := count Φ B s g' (by omega)
  have hGInProof_2 : 𝒞 ⊆ {κ : FrameTopSideSideData Φ B s | NatAbsCondition g' κ} := fun κ hκ => heightLeFinrank κ hκ
  have h𝒞 : 𝒞.Finite := hfin.subset hGInProof_2
  have : Fintype 𝒞 := h𝒞.fintype
  have hCardEqBy_82 : Fintype.card 𝒞 ≤ G g' := by
    rw [Set.fintypeCard_eq_ncard]
    exact (Set.ncard_le_ncard hGInProof_2 hfin).trans hcountImpl
  have hGInProof_4 : 1 ≤ finrankEqSubmodule := by omega
  set g'' : ℕ := finrankEqSubmodule * g' + D' + G g' with gInProof_5
  have hGEqLeMulOfPosLeft : g' ≤ g'' := (Nat.le_mul_of_pos_left g' hGInProof_4).trans (by omega)
  have hGIdentity_3 : g'' ≤ G^[8] g' :=
    addLePow_89 hG (hPowEqAddBound_2.trans (hG.powLeSize le_rfl hgg')) (hStalkIdealBound.trans ((hG.powBoundInProof_4
      (hG.add_memInProof (show g ≤ G^[0] g from le_rfl) ((show n ≤ g by omega).trans le_rfl))).trans (hG.powLeSize le_rfl hgg')))
  have hOneLeLogDiscr : finrankEqSubmodule * l + (finrankEqSubmodule * D + D') + Fintype.card 𝒞 ≤ g'' := by
    have : finrankEqSubmodule * l + finrankEqSubmodule * D ≤ finrankEqSubmodule * g' := by rw [← mul_add]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  have hsize : ∀ f : 𝒞, NatAbsCondition g'' { f.1 with N := finrankEqSubmodule * f.1.N } := fun f =>
    ⟨fun i => ((heightLeFinrank f.1 f.2).1 i).trans hGEqLeMulOfPosLeft, by
      have h1 := (heightLeFinrank f.1 f.2).2
      show f.1.ε + finrankEqSubmodule * f.1.N ≤ g''
      have h2 : f.1.ε + finrankEqSubmodule * f.1.N ≤ finrankEqSubmodule * g' := by nlinarith
      omega⟩
  obtain ⟨𝒜, hFormHeightCover, hEt, formHeightImpl, hEvalGtElim⟩ := cover γ Φ B s 𝓜 𝒞 (fun f => { f.1 with N := finrankEqSubmodule * f.1.N }) (finrankEqSubmodule * l)
    (finrankEqSubmodule * D + D') g'' (mvPolynomialBoundedDegree_2 extInProof_2 (hgg'.trans hGEqLeMulOfPosLeft)) hOneLeLogDiscr hsize
  have unitInProof_2 : 𝒜.AlgebraMapRedCondition I n (max e p₀) e := by
    intro p _ hp c hc
    obtain ⟨Q₀, inrInProof_38, hLtOfLeOfLtLeMaxRight, hR₀⟩ := idealSpan_48 p (lt_of_le_of_lt (le_max_right _ _) hp) c hc
    obtain ⟨m, Q, A, h, hh, hdegImpl, hEqInProof_34, hA⟩ := he p (lt_of_le_of_lt (le_max_left _ _) hp) c hc Q₀ inrInProof_38 hLtOfLeOfLtLeMaxRight
    have hR : ∀ (i : Fin m) (f : 𝒞), ∃ R, R ∈ submoduleDep p _ _ 1 e ∧
        FrameTopSideSideData.SubfieldWittVectorCondition 𝓜 { f.1 with N := finrankEqSubmodule * f.1.N } (finrankEqSubmodule * l) (finrankEqSubmodule * D + D') p n c (Q i) R := by
      intro i f
      obtain ⟨R₀, hSizes, hTriIdentity⟩ := hR₀ f.1 f.2
      exact (hA i).2 f.1 l D R₀ hSizes hTriIdentity
    choose R hEvalGt hSubalgebraEndMembership using hR
    refine ⟨m, Q, A, R, h, hh, hdegImpl, hEqInProof_34, fun i => ⟨qMemDep (hA i).1 ?_, fun f => ⟨qMemDep (hEvalGt i f) ?_,
      formHeightImpl p n c f (Q i) (R i f) (hSubalgebraEndMembership i f)⟩⟩⟩ <;> exact Nat.cast_le.2 (le_max_left _ _)
  set constInProof_2 : ℕ := G g'' + 8 * (g' + e + G g' + 1) with constG
  have hPowEqLeRfl_5 : constInProof_2 ≤ G^[12] g' := addLePow_95 hG hGIdentity_3 (heG.trans (hG.powLeSize le_rfl hgg'))
  have hConstIdentity_5 : g' ≤ constInProof_2 := by omega
  have hsum : n + max e p₀ + e + d + Fintype.card γ + Fintype.card (Fin s) + Fintype.card Bool +
      Fintype.card (TowerConstantsImpl Φ s) + Fintype.card 𝒞 ≤ constInProof_2 := by
    have hmax : max e p₀ ≤ e + p₀ := max_le (by omega) (by omega)
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin, Fintype.card_bool]
    omega
  have hr0 : 0 < r := by
    by_contra h0
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg g' : (0 : ℝ) ≤ g') (not_lt.1 h0)
    linarith
  have scaleInProof_5 : max (max C C') 0 ≤ (constInProof_2 : ℝ) := by
    have h1 : (g : ℝ) ≤ constInProof_2 := Nat.cast_le.2 (hgg'.trans hConstIdentity_5)
    have h2 : (g' : ℝ) ≤ constInProof_2 := Nat.cast_le.2 hConstIdentity_5
    exact max_le (max_le (by linarith) (by linarith)) (Nat.cast_nonneg _)
  have asIdealInProof_4 : 1 ≤ (constInProof_2 : ℝ) * r := hr.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hConstIdentity_5) hr0.le)
  obtain ⟨ρ, hGBound_2, hDenIdentity_3⟩ := product γ (Fin s) Bool (TowerConstantsImpl Φ s) 𝒞 𝒜 I n (max e p₀) e d constInProof_2 1 (max (max C C') 0) r
    trivial hn (hEt I elimPos) unitInProof_2 hsum (boundedDegree_12 hFormHeightCover (by omega)) (by rw [mul_one]; exact_mod_cast
      (show 1 ≤ constInProof_2 by omega)) scaleInProof_5 asIdealInProof_4
  have hρ : 0 < ρ := by
    by_contra h0
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (G constInProof_2) : (0 : ℝ) ≤ G constInProof_2) (not_lt.1 h0)
    linarith
  have hGG' : (G constInProof_2 : ℝ) ≤ G' g' := Nat.cast_le.2 (hL.le (hG.powBoundInProof_4 hPowEqLeRfl_5) (by norm_num))
  refine ⟨ρ, hGBound_2.trans (mul_le_mul_of_nonneg_right hGG' hρ.le), ?_⟩
  intro F _ _ hd J c t ϑ v u a b hdisc hc hcg hValuePos_4 hvImpl hu hdl hW hOneIdentity_13 ha hb horder
  have hJImpl : 0 ≤ J := by
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero (K := F))
    have h2 : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg h1
    have h3 : 0 < ρ * J := by linarith
    exact (pos_of_mul_pos_right h3 hρ.le).le
  have hd0Impl : (0 : ℝ) < d := by rw [← hd]; exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ F)
  obtain ⟨-, hinv, oneLeExpExp, -, -⟩ := elimPos F c t ϑ v hc (isUnit_iff_ne_zero.2 hdl) hW hOneIdentity_13
  have hv0Impl : ∀ g, v g ≠ 0 := fun g h0 => by
    have h1 := hinv g
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have hMvPolynomialNeMulNeZero : ∀ (κ : FrameTopSideSideData Φ B s) (l₀ D₀ : ℕ), κ.mvPolynomialInProof_4 𝓜 l₀ D₀ v u ≠ 0 := fun κ l₀ D₀ =>
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ (hv0Impl _)) (pow_ne_zero _ (hv0Impl _))) (Units.ne_zero _)
  obtain ⟨hD0, hPolynomialGtAlgebraMap, hz, hβ⟩ := hEvalGtElim F c t ϑ v u hdl hW hOneIdentity_13
  have hle : ∀ x : ℝ, x ≤ max (max C C') 0 → x * J ≤ max (max C C') 0 * J := fun x hx =>
    mul_le_mul_of_nonneg_right hx hJImpl
  let a' : InfinitePlace F → 𝒞 := fun w => ⟨a w, (ha w).1⟩
  let b' : FinitePlace F → 𝒞 := fun w => ⟨b w, (hb w).1⟩
  have hfunImpl : (fun f : 𝒞 => evalDerivation c (Sum.elim t fun j => (u j : F)) ϑ (𝒜.β f) /
      derivationInProof_2 c (Sum.elim t fun j => (u j : F)) 𝒜.D) =
      fun f : 𝒞 => f.1.mvPolynomialInProof_4 𝓜 l D v u ^ finrankEqSubmodule * v f.1.top ^ D' := by
    funext f
    rw [hβ f]
    simp only [FrameTopSideSideData.mvPolynomialInProof_4, Units.val_pow_eq_pow_val]
    ring
  have hMvPolynomialEval_3 := powEqAdd_2 (fun f : 𝒞 => f.1.mvPolynomialInProof_4 𝓜 l D v u) (fun f : 𝒞 => v f.1.top)
    (fun f => hMvPolynomialNeMulNeZero _ _ _) (fun f => hv0Impl _) finrankEqSubmodule D' a' b'
  have hS : infinitePlaceMult_2 (fun f : 𝒞 => f.1.mvPolynomialInProof_4 𝓜 l D v u) a' b' =
      infinitePlaceMult_2 (fun κ : FrameTopSideSideData Φ B s => κ.mvPolynomialInProof_4 𝓜 l D v u) a b := rfl
  have hT : -(∑ g, logHeight₁ (v g)) ≤ infinitePlaceMult_2 (fun f : 𝒞 => v f.1.top) a' b' := by
    have := infinitePlaceLeLogHeight_2 supportFinitePlace v hv0Impl (fun w => (a w).top) (fun w => (b w).top)
    show -(∑ g, logHeight₁ (v g)) ≤ -(∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (v (a w).top)) +
      ∑ᶠ w : FinitePlace F, Real.log (w (v (b w).top)))
    linarith
  have hH : ∑ g, logHeight₁ (v g) ≤ Fintype.card Φ * (d * (max C 0 * J)) := by
    have hg : ∀ g, logHeight₁ (v g) ≤ d * (max C 0 * J) := fun g => by
      have h1 := hvImpl g
      rw [AbcStatement.ht, hd, div_le_iff₀ hd0Impl] at h1
      have h2 : C * J ≤ max C 0 * J := mul_le_mul_of_nonneg_right (le_max_left _ _) hJImpl
      calc logHeight₁ (v g) ≤ C * J * d := h1
        _ ≤ max C 0 * J * d := mul_le_mul_of_nonneg_right h2 hd0Impl.le
        _ = d * (max C 0 * J) := by ring
    calc ∑ g, logHeight₁ (v g) ≤ ∑ _g : Φ, (d : ℝ) * (max C 0 * J) := Finset.sum_le_sum fun g _ => hg g
      _ = Fintype.card Φ * (d * (max C 0 * J)) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hAevalEqPow : (D' : ℝ) * Fintype.card Φ * max C 0 + 1 ≤ finrankEqSubmodule := by
    have h1 : max C 0 ≤ (g : ℝ) := max_le hExpSymNonneg (Nat.cast_nonneg _)
    have h2 : (D' : ℝ) * Fintype.card Φ * max C 0 ≤ D' * Fintype.card Φ * g :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    rw [cardMax_5]
    push_cast
    linarith
  have hordImpl : 1 * J ≤ infinitePlaceMult_2 (fun f : 𝒞 => evalDerivation c (Sum.elim t fun j => (u j : F)) ϑ (𝒜.β f) /
      derivationInProof_2 c (Sum.elim t fun j => (u j : F)) 𝒜.D) a' b' := by
    rw [hfunImpl, hMvPolynomialEval_3, hS]
    have hDMemJ : 0 ≤ (d : ℝ) * J := mul_nonneg hd0Impl.le hJImpl
    have h1 : (finrankEqSubmodule : ℝ) * (d * J) ≤ finrankEqSubmodule * infinitePlaceMult_2 (fun κ : FrameTopSideSideData Φ B s => κ.mvPolynomialInProof_4 𝓜 l D v u) a b :=
      mul_le_mul_of_nonneg_left horder (Nat.cast_nonneg _)
    have h2 : (D' : ℝ) * -(∑ g, logHeight₁ (v g)) ≤ D' * infinitePlaceMult_2 (fun f : 𝒞 => v f.1.top) a' b' :=
      mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg _)
    have h3 : (D' : ℝ) * ∑ g, logHeight₁ (v g) ≤ D' * (Fintype.card Φ * (d * (max C 0 * J))) :=
      mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg _)
    have h4 : ((D' : ℝ) * Fintype.card Φ * max C 0 + 1) * (d * J) ≤ finrankEqSubmodule * (d * J) :=
      mul_le_mul_of_nonneg_right hAevalEqPow hDMemJ
    have hdn : 0 < d := by exact_mod_cast hd0Impl
    have hd1Impl : (1 : ℝ) ≤ d := by exact_mod_cast hdn
    have h5 : J ≤ d * J := le_mul_of_one_le_left hJImpl hd1Impl
    linarith
  exact hDenIdentity_3 F hd J c (Sum.elim t fun j => (u j : F)) ϑ a' b' hdisc hc hcg
    (fun i => match i with
      | .inl i => by
        show ht (t i) ≤ _
        rw [← oneLeExpExp i]
        exact (hvImpl _).trans (hle _ ((le_max_left C C').trans (le_max_left _ 0)))
      | .inr j => (hu j).trans (hle _ ((le_max_right C C').trans (le_max_left _ 0))))
    (hValuePos_4.trans (hle _ ((le_max_left C C').trans (le_max_left _ 0)))) hD0 hPolynomialGtAlgebraMap
    (fun f h0 => hMvPolynomialNeMulNeZero _ _ _ (by rw [← hβ f, h0, zero_div]))
    (fun w i => by rw [hz (b' w) i]; exact (hb w).2 i) (fun w i => by rw [hz (a' w) i]; exact (ha w).2 i) hordImpl

end Arithmetic.V.EffectiveForm.ModelProximityRelations
