module
public import P.EffectiveVojtaInequality.WittTaylorExpansion.LiftCondition
public import P.EffectiveVojtaInequality.ModelProximityRelations.FamilyCover
public import P.EffectiveVojtaInequality.ModelProximityRelations.SupportFinitePlace

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.ModelProximityRelations
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials NumberField Module AbcStatement Height Arithmetic.V.FinitePlaceCoreTheory
open Arithmetic.WittVectorMethod.Core (ModelInProof)
open Fintype (card)

private theorem powBoundInProof_1772 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : (b + 1) ^ 3 ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · norm_num
  · calc (b + 1) ^ 3 ≤ (b + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem bBound_2 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : b ≤ G b :=
  (Nat.le_succ b).trans ((Nat.le_self_pow (by norm_num) _).trans (powBoundInProof_1772 hG b))

private theorem powLePowLeftPowLePowRightLe_4 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : 4 ≤ G b :=
  calc 4 = 2 ^ 2 := by norm_num
    _ ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

private theorem powBoundInProof_95 {G G' : ℕ → ℕ} (h : Lift G G') {i : ℕ} (hi : i ≤ 99) (b : ℕ) :
    G^[i] b ≤ G' b :=
  (Function.monotone_iterate_of_id_le (fun x => bBound_2 h.1 x) hi b).trans (h.2 b)

private theorem boundedDegree_8 {σ : Type} {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ}
    (hP : Bounded g P) : Bounded g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem boundedDegree_29 {σ : Type} {g g' : ℕ} (h : g ≤ g')
    {q : Polynomial (MvPolynomial σ ℤ)} (hq : NatDegreeBoundedDegreeCondition g q) : NatDegreeBoundedDegreeCondition g' q :=
  ⟨hq.1.trans h, fun k => boundedDegree_8 h (hq.2 k)⟩

private theorem boundedDegree_99 {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s : ℕ}
    {𝓜 : ModelInProof γ s Φ B} {g g' : ℕ} (h : g ≤ g') (hM : CardBoundedDegreeCondition g 𝓜) : CardBoundedDegreeCondition g' 𝓜 :=
  ⟨hM.1.trans h, boundedDegree_8 h hM.2.1, boundedDegree_29 h hM.2.2.1,
    fun f => boundedDegree_29 h (hM.2.2.2.1 f), fun β => boundedDegree_8 h (hM.2.2.2.2 β)⟩

private theorem boundedDegree_34 {γ ι ζ φ : Type} {𝒜 : UniformlyEncardCondition γ ι ζ φ} {g g' : ℕ} (h : g ≤ g')
    (hA : BoundedDegreeCondition_2 g 𝒜) : BoundedDegreeCondition_2 g' 𝒜 :=
  ⟨boundedDegree_8 h hA.1, boundedDegree_29 h hA.2.1, fun f i => boundedDegree_29 h (hA.2.2.1 f i),
    fun f => boundedDegree_29 h (hA.2.2.2 f)⟩

private theorem addBound_752 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : 2 * (b * b) + 3 * b + 1 ≤ G b := by
  refine le_trans ?_ (powBoundInProof_1772 hG b)
  have : 0 ≤ b * b * b := Nat.zero_le _
  nlinarith

theorem liftCondition_27 : LiftCondition_31 := by
  intro G G' hG family cover count product γ Φ B _ _ _ s 𝓜 I n k g C elimPos hcomp hbdImpl hn hnk hExpSymNonneg
  have subgroupNormSq := hG.1
  have mono := subgroupNormSq.1
  have hself := bBound_2 subgroupNormSq
  have toIntegerInProof := powBoundInProof_1772 subgroupNormSq
  have heightLeFinrank := hbdImpl.1
  obtain ⟨D', hStalkIdealBound, hD'⟩ := family γ Φ B s 𝓜 I g elimPos hcomp hbdImpl n hn
  set finrankEqSubmodule : ℕ := D' * card Φ * g + 1 with cardMax_5
  obtain ⟨e, hLtSuccIffIdentity_2, he⟩ := hD' k finrankEqSubmodule
  have hgm : g ≤ G (G g) := (hself g).trans (hself _)
  have hByIdentity_698 : D' ≤ G (G g) := by
    refine hStalkIdealBound.trans (mono ?_)
    have := addBound_752 subgroupNormSq g
    have : 0 ≤ g * g := Nat.zero_le _
    omega
  have hByIdentity_637 : finrankEqSubmodule ≤ G (G (G g)) := by
    have h1 : card Φ ≤ G (G g) := by omega
    have h2 := toIntegerInProof (G (G g))
    have h3 : D' * card Φ * g ≤ G (G g) * G (G g) * G (G g) := by gcongr
    nlinarith
  have hExpIdentity_6 : e ≤ G (G (G (G (G g)))) := by
    refine hLtSuccIffIdentity_2.trans (mono ?_)
    have h1 := addBound_752 subgroupNormSq (G (G (G g)))
    have h2 : g ≤ G (G (G g)) := hgm.trans (hself _)
    have : 0 ≤ G (G (G g)) * G (G (G g)) := Nat.zero_le _
    omega
  refine ⟨e, hExpIdentity_6.trans (powBoundInProof_95 hG (by norm_num : 5 ≤ 99) g), ?_⟩
  intro 𝒞 l D p₀ d g' C' r hg' hC' hr hsize idealSpan_48
  have hgg' : g ≤ g' := by omega
  obtain ⟨hfin, hcard⟩ := count Φ B s g' (by omega)
  have : Fintype 𝒞 := (hfin.subset fun κ hκ => hsize κ hκ).fintype
  have hCardEqBy_168 : card 𝒞 ≤ G g' := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact (Set.ncard_le_ncard (fun κ hκ => hsize κ hκ) hfin).trans hcard
  set b := G (G (G g')) with hcposInProof_3
  have hBBound_16 : g' ≤ b := (hself g').trans ((hself _).trans (hself _))
  have hMonoIdentity_58 : finrankEqSubmodule ≤ b := hByIdentity_637.trans (mono (mono (mono hgg')))
  have hMonoIdentity_24 : D' ≤ b := hByIdentity_698.trans ((mono (mono hgg')).trans (hself _))
  have hcb : card 𝒞 ≤ b := hCardEqBy_168.trans (mono ((hself g').trans (hself _)))
  have hb1 := toIntegerInProof b
  have hImageBound : finrankEqSubmodule * l + (finrankEqSubmodule * D + D') + card 𝒞 ≤ G b := by
    have h1 : finrankEqSubmodule * l ≤ b * b := Nat.mul_le_mul hMonoIdentity_58 (by omega)
    have h2 : finrankEqSubmodule * D ≤ b * b := Nat.mul_le_mul hMonoIdentity_58 (by omega)
    nlinarith
  have hAevalIdentity_7 : ∀ f : 𝒞, NatAbsCondition (G b) { f.1 with N := finrankEqSubmodule * f.1.N } := by
    intro f
    obtain ⟨h1, h2⟩ := hsize f.1 f.2
    refine ⟨fun i => (h1 i).trans (hBBound_16.trans (hself b)), ?_⟩
    have h3 : finrankEqSubmodule * f.1.N ≤ b * b := Nat.mul_le_mul hMonoIdentity_58 (by omega)
    change f.1.ε + finrankEqSubmodule * f.1.N ≤ G b
    nlinarith
  obtain ⟨𝒜, hFormHeightCover_2, hEt, formHeightImpl, hEvalGtElim⟩ := cover γ Φ B s 𝓜 𝒞 (fun f => { f.1 with N := finrankEqSubmodule * f.1.N })
    (finrankEqSubmodule * l) (finrankEqSubmodule * D + D') (G b) (boundedDegree_99 (hgg'.trans (hBBound_16.trans (hself b))) hbdImpl) hImageBound
    hAevalIdentity_7
  have unitInProof_2 : 𝒜.AlgebraMapRedCondition I n (max e p₀) e := by
    intro p _ hp c hc
    obtain ⟨Q₀, inrInProof_38, hLtOfLeOfLtLeMaxRight, hR₀⟩ := idealSpan_48 p (lt_of_le_of_lt (le_max_right _ _) hp) c hc
    obtain ⟨m, Q, A, h, hh, hdegImpl, hEqInProof_34, hA⟩ :=
      he p (lt_of_le_of_lt (le_max_left _ _) hp) c hc Q₀ inrInProof_38 hLtOfLeOfLtLeMaxRight
    have hR : ∀ (i : Fin m) (f : 𝒞), ∃ R, R ∈ submoduleDep p _ _ 1 e ∧
        FrameTopSideSideData.SubfieldWittVectorCondition 𝓜 { f.1 with N := finrankEqSubmodule * f.1.N } (finrankEqSubmodule * l) (finrankEqSubmodule * D + D') p n c (Q i) R := by
      intro i f
      obtain ⟨R₀, hSizes, hTriIdentity⟩ := hR₀ f.1 f.2
      exact (hA i).2 f.1 l D R₀ hSizes hTriIdentity
    choose R hEvalGt hSubalgebraEndMembership using hR
    refine ⟨m, Q, A, R, h, hh, hdegImpl, hEqInProof_34, fun i => ⟨qMemDep (hA i).1 ?_,
      fun f => ⟨qMemDep (hEvalGt i f) ?_, formHeightImpl p n c f (Q i) (R i f) (hSubalgebraEndMembership i f)⟩⟩⟩ <;>
      exact Nat.cast_le.2 (le_max_left _ _)
  set g₂ := G (G b) with hggInProof
  have hAddEqBy_31 : b ≤ g₂ := (hself b).trans (hself _)
  have hMonoIdentity_64 : e ≤ g₂ := hExpIdentity_6.trans (mono (mono (mono (mono (mono hgg')))))
  have hHgg : 4 ≤ g₂ := powLePowLeftPowLePowRightLe_4 subgroupNormSq _
  have hHzint : g₂ ≤ G g₂ := hself g₂
  have hMaxCard : n + max e p₀ + e + d + card γ + card (Fin s) + card Bool + card (TowerConstantsImpl Φ s) +
      card 𝒞 ≤ G g₂ := by
    simp only [TowerConstantsImpl, Fintype.card_sum, Fintype.card_option, Fintype.card_fin, Fintype.card_bool]
    have h1 := addBound_752 subgroupNormSq g₂
    have h2 : max e p₀ ≤ e + p₀ := max_le (by omega) (by omega)
    have h3 : 4 * g₂ ≤ g₂ * g₂ := Nat.mul_le_mul_right g₂ hHgg
    omega
  have hMulBound_24 : (g : ℝ) ≤ G g₂ := by exact_mod_cast hgg'.trans (hBBound_16.trans (hAddEqBy_31.trans hHzint))
  have hCoeToNNRealIdentity_4 : (g' : ℝ) ≤ G g₂ := by exact_mod_cast hBBound_16.trans (hAddEqBy_31.trans hHzint)
  have hr0 : 0 < r := pos_of_mul_pos_right (by linarith) (Nat.cast_nonneg g')
  obtain ⟨ρ, hρ, hDenIdentity_3⟩ := product γ (Fin s) Bool (TowerConstantsImpl Φ s) 𝒞 𝒜 I n (max e p₀) e d (G g₂) 1
    (max (max C C') 0) r trivial hn (hEt I elimPos) unitInProof_2 hMaxCard (boundedDegree_34 hHzint hFormHeightCover_2)
    (by rw [mul_one]; exact_mod_cast (hHgg.trans hHzint).trans' (by norm_num))
    (max_le (max_le (hExpSymNonneg.trans hMulBound_24) (hC'.trans hCoeToNNRealIdentity_4)) (Nat.cast_nonneg _))
    (hr.trans (mul_le_mul_of_nonneg_right hCoeToNNRealIdentity_4 hr0.le))
  have hDominantModulusEqLtOfLeOfNe : 0 < ρ :=
    pos_of_mul_pos_right (by linarith) (Nat.cast_nonneg (G (G g₂)))
  have coefficientNormInProof_5 : (G (G g₂) : ℝ) ≤ G' g' := by
    exact_mod_cast powBoundInProof_95 hG (by norm_num : 7 ≤ 99) g'
  refine ⟨ρ, hρ.trans (mul_le_mul_of_nonneg_right coefficientNormInProof_5 hDominantModulusEqLtOfLeOfNe.le), ?_⟩
  intro F _ _ hd J c t ϑ v u a₀ b₀ hdisc hc hcg hValuePos_4 hvImpl hu hdl hW hOneIdentity_13 ha hb horder
  have hJImpl : 0 ≤ J := by
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
      exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero (K := F))
    have h2 : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg h1
    exact (pos_of_mul_pos_right (by linarith : 0 < ρ * J) hDominantModulusEqLtOfLeOfNe.le).le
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
  let a' : InfinitePlace F → 𝒞 := fun w => ⟨a₀ w, (ha w).1⟩
  let b' : FinitePlace F → 𝒞 := fun w => ⟨b₀ w, (hb w).1⟩
  have hfunImpl : (fun f : 𝒞 => evalDerivation c (Sum.elim t fun j => (u j : F)) ϑ (𝒜.β f) /
      derivationInProof_2 c (Sum.elim t fun j => (u j : F)) 𝒜.D) =
      fun f : 𝒞 => f.1.mvPolynomialInProof_4 𝓜 l D v u ^ finrankEqSubmodule * v f.1.top ^ D' := by
    funext f
    rw [hβ f]
    simp only [FrameTopSideSideData.mvPolynomialInProof_4, Units.val_pow_eq_pow_val]
    ring
  have hsum := powEqAdd_2 (fun f : 𝒞 => f.1.mvPolynomialInProof_4 𝓜 l D v u) (fun f : 𝒞 => v f.1.top)
    (fun f => hMvPolynomialNeMulNeZero _ _ _) (fun f => hv0Impl _) finrankEqSubmodule D' a' b'
  have hS : infinitePlaceMult_2 (fun f : 𝒞 => f.1.mvPolynomialInProof_4 𝓜 l D v u) a' b' =
      infinitePlaceMult_2 (fun κ : FrameTopSideSideData Φ B s => κ.mvPolynomialInProof_4 𝓜 l D v u) a₀ b₀ := rfl
  have hT : -(∑ g, logHeight₁ (v g)) ≤ infinitePlaceMult_2 (fun f : 𝒞 => v f.1.top) a' b' := by
    have := infinitePlaceLeLogHeight_2 supportFinitePlace v hv0Impl (fun w => (a₀ w).top) (fun w => (b₀ w).top)
    change -(∑ g, logHeight₁ (v g)) ≤ -(∑ w : InfinitePlace F, (w.mult : ℝ) *
      Real.log (w (v (a₀ w).top)) + ∑ᶠ w : FinitePlace F, Real.log (w (v (b₀ w).top)))
    linarith
  have hH : ∑ g, logHeight₁ (v g) ≤ card Φ * (d * (max C 0 * J)) := by
    have hg : ∀ g, logHeight₁ (v g) ≤ d * (max C 0 * J) := fun g => by
      have h1 := hvImpl g
      rw [AbcStatement.ht, hd, div_le_iff₀ hd0Impl] at h1
      have h2 : C * J ≤ max C 0 * J := mul_le_mul_of_nonneg_right (le_max_left _ _) hJImpl
      calc logHeight₁ (v g) ≤ C * J * d := h1
        _ ≤ max C 0 * J * d := mul_le_mul_of_nonneg_right h2 hd0Impl.le
        _ = d * (max C 0 * J) := by ring
    calc ∑ g, logHeight₁ (v g) ≤ ∑ _g : Φ, (d : ℝ) * (max C 0 * J) :=
          Finset.sum_le_sum fun g _ => hg g
      _ = card Φ * (d * (max C 0 * J)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hAevalEqPow : (D' : ℝ) * card Φ * max C 0 + 1 ≤ finrankEqSubmodule := by
    have hCm : max C 0 ≤ (g : ℝ) := max_le hExpSymNonneg (Nat.cast_nonneg g)
    rw [cardMax_5]
    push_cast
    gcongr
  have hordImpl : 1 * J ≤ infinitePlaceMult_2 (fun f : 𝒞 => evalDerivation c (Sum.elim t fun j => (u j : F)) ϑ (𝒜.β f) /
      derivationInProof_2 c (Sum.elim t fun j => (u j : F)) 𝒜.D) a' b' := by
    rw [hfunImpl, hsum, hS]
    have hDMemJ : 0 ≤ (d : ℝ) * J := mul_nonneg hd0Impl.le hJImpl
    have h1 : (finrankEqSubmodule : ℝ) * (d * J) ≤ finrankEqSubmodule * infinitePlaceMult_2 (fun κ : FrameTopSideSideData Φ B s => κ.mvPolynomialInProof_4 𝓜 l D v u) a₀ b₀ :=
      mul_le_mul_of_nonneg_left horder (Nat.cast_nonneg _)
    have h2 : (D' : ℝ) * -(∑ g, logHeight₁ (v g)) ≤ D' * infinitePlaceMult_2 (fun f : 𝒞 => v f.1.top) a' b' :=
      mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg _)
    have h3 : (D' : ℝ) * ∑ g, logHeight₁ (v g) ≤ D' * (card Φ * (d * (max C 0 * J))) :=
      mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg _)
    have h4 : ((D' : ℝ) * card Φ * max C 0 + 1) * (d * J) ≤ finrankEqSubmodule * (d * J) :=
      mul_le_mul_of_nonneg_right hAevalEqPow hDMemJ
    have hd1Impl : (1 : ℝ) ≤ d := by
      have : 0 < d := by exact_mod_cast hd0Impl
      exact_mod_cast this
    have h5 : J ≤ d * J := le_mul_of_one_le_left hJImpl hd1Impl
    linarith
  have hCmax : C ≤ max (max C C') 0 := (le_max_left C C').trans (le_max_left _ 0)
  exact hDenIdentity_3 F hd J c (Sum.elim t fun j => (u j : F)) ϑ a' b' hdisc hc hcg
    (fun i => match i with
      | .inl i => by
        change ht (t i) ≤ _
        rw [← oneLeExpExp i]
        exact (hvImpl _).trans (hle _ hCmax)
      | .inr j => (hu j).trans (hle _ ((le_max_right C C').trans (le_max_left _ 0))))
    (hValuePos_4.trans (hle _ hCmax)) hD0 hPolynomialGtAlgebraMap
    (fun f h0 => hMvPolynomialNeMulNeZero _ _ _ (by rw [← hβ f, h0, zero_div]))
    (fun w i => by rw [hz (b' w) i]; exact (hb w).2 i)
    (fun w i => by rw [hz (a' w) i]; exact (ha w).2 i) hordImpl

end Arithmetic.V.EffectiveForm.ModelProximityRelations
