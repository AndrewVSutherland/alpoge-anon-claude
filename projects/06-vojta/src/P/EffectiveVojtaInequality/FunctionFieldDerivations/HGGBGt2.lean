import P.EffectiveVojtaInequality.FunctionFieldDerivations.VojtaBound
import P.EffectiveVojtaInequality.FunctionFieldDerivations.ModelGate

noncomputable section
namespace Arithmetic.AllDegreesForm.UniformVojtaSteps.ExplicitInequalitiesImpl
open AbcStatement NumberField Height MvPolynomial Module Arithmetic.V Arithmetic.V.MvPolynomialPolynomialRootClsData
open AbcStatement (ht)
open Arithmetic.WittVectorMethod.Core (ModelInProof)
open Arithmetic.V.EffectiveForm (ValuationCondition Lift Bounded CardBoundedDegreeCondition AlgOfSize FieldCharZeroCharZeroQuotData)
open Arithmetic.V.EffectiveForm.Field (SizedImpl FormsNcardCondition)
open Fintype (card)

private theorem boundedDegree {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded g P) (hg : g ≤ g') :
    Bounded g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem algOfSize {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : AlgOfSize g y x)
    (hg : g ≤ g') : AlgOfSize g' y x :=
  let ⟨H, hH, hb, hx⟩ := h
  ⟨H, hH, boundedDegree hb hg, hx⟩

private theorem arithmeticOne {σ F : Type} [Field F] [NumberField F] {e e' : ℕ} {r : ℝ} {t : σ → F}
    (h : MvPolynomialAevalCondition_2 e r t) (he : e ≤ e') : MvPolynomialAevalCondition_2 e' r t :=
  let ⟨H, hH, hdegImpl, hFinrankIdentity, logHeightLeFinrank⟩ := h
  ⟨H, hH, hdegImpl.trans he, hFinrankIdentity, logHeightLeFinrank⟩

private theorem mvPolynomialBoundedDegree_2 {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s : ℕ} {𝓜 : ModelInProof γ s Φ B}
    {g g' : ℕ} (h : CardBoundedDegreeCondition g 𝓜) (hg : g ≤ g') : CardBoundedDegreeCondition g' 𝓜 :=
  ⟨h.1.trans hg, boundedDegree h.2.1 hg, ⟨h.2.2.1.1.trans hg, fun k => boundedDegree (h.2.2.1.2 k) hg⟩,
    fun f => ⟨(h.2.2.2.1 f).1.trans hg, fun k => boundedDegree ((h.2.2.2.1 f).2 k) hg⟩,
    fun β => boundedDegree (h.2.2.2.2 β) hg⟩

private theorem boundedDegreeMvPolynomial_2 {σ : Type} (g : ℕ) : Bounded g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [MvPolynomial.support_one]
  simpa using Nat.one_le_two_pow

private theorem powBoundInProof_49 {G : ℕ → ℕ} (hG : ValuationCondition G) (m : ℕ) : (m + 2) ^ 2 ≤ G m :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 m)

private theorem mulLePow_3 {G : ℕ → ℕ} (hG : ValuationCondition G) (m : ℕ) : m ≤ G m :=
  le_trans (by nlinarith) (powBoundInProof_49 hG m)

private theorem powBoundInProof_6 {G : ℕ → ℕ} (hG : ValuationCondition G) {m n : ℕ} (h : m ≤ n) (b : ℕ) :
    G^[m] b ≤ G^[n] b := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => exact ih.trans (by rw [Function.iterate_succ_apply']; exact mulLePow_3 hG _)

private theorem powBoundInProof_185 {G G' : ℕ → ℕ} (hL : Lift G G') {k : ℕ} (hk : k ≤ 99) (b : ℕ) : G^[k] b ≤ G' b :=
  (powBoundInProof_6 hL.1 hk b).trans (hL.2 b)

private theorem aevalEqSupport_4 {γ ι K : Type} [CommRing K] (c : γ → K) (x : ι → K) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval (Sum.elim c x) f = derivationInProof_2 c x f := rfl

private theorem valueNonneg_2 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem zLeMul {a ρ x J : ℝ} (hρ : 0 ≤ ρ) (hx : 0 ≤ x) (ha : 1 ≤ a * ρ) (h : a * x ≤ J) :
    x ≤ ρ * J :=
  calc x ≤ (a * ρ) * x := le_mul_of_one_le_left hx ha
    _ = ρ * (a * x) := by ring
    _ ≤ ρ * J := mul_le_mul_of_nonneg_left h hρ

theorem hGGBGt : LiftEffectiveFormCondition := by
  intro hSLImpl G G' hL bGt model gate g X τ γ ι _ _ _ y c w hS hs B _ ξ hB hAlgOfSizeGt hξ
  classical
  have hG := hL.1
  obtain ⟨Φ, B', _, _, 𝓜, ϑ, v, extInProof_2, hAlgOfSizeEqBy_3, hvs, elimPos, hcomplete, hdl, hW, hOneIdentity_13, hph, hfr⟩ :=
    model g X τ γ ι y c w hS hs B ξ hB hAlgOfSizeGt hξ
  choose node perm hπ using hfr
  let E : FieldCharZeroCharZeroQuotData := FieldCharZeroCharZeroQuotData.mk X.K τ y hS.indep
  have hBGtIdentity_10 : EffectiveForm.SizeCalculus.AlgOfSizeNatAbsCondition G := bGt.1
  have mvPolynomialDistinct : EffectiveForm.SizeCalculus.AlgOfSizeQuotOfSizeCondition G := bGt.2.1
  let A₁ : Finset X.K := Finset.univ.image c
  let A₂ : Finset X.K := Finset.univ.image X.T
  let A₃ : Finset X.K := {ϑ, (derivationInProof_2 c X.T 𝓜.dl)⁻¹}
  let A₄ : Finset X.K := Finset.univ.image v
  let univImage_40 : Finset X.K := Finset.univ.image fun p : B × Fin X.s => ξ p.1 p.2
  let univImage_39 : Finset X.K := Finset.univ.image fun β => matrixDet_2 X.D (ξ β)
  let 𝒢 : Finset X.K := A₁ ∪ A₂ ∪ A₃ ∪ A₄ ∪ univImage_40 ∪ univImage_39
  have hN : ∀ k ≤ 3, G^[k] g ≤ G^[3] g := fun k hk => powBoundInProof_6 hG hk g
  have inlInr := hN 0 (by norm_num)
  have hN1 := hN 1 (by norm_num)
  have hN2 := hN 2 (by norm_num)
  simp only [Function.iterate_zero, id, Function.iterate_one] at inlInr hN1
  have hinv : AlgOfSize (G (G g)) y (derivationInProof_2 c X.T 𝓜.dl)⁻¹ := by
    refine (mvPolynomialDistinct E (G g) (γ ⊕ Fin X.s)).1 (Sum.elim c X.T) _ (fun l => ?_)
      ⟨1, 𝓜.dl, boundedDegreeMvPolynomial_2 _, extInProof_2.2.1, by rw [aevalEqSupport_4]; exact hdl, ?_⟩
    · rcases l with j | i
      · exact algOfSize (hS.size.1 j) (mulLePow_3 hG g)
      · exact algOfSize (hS.size.2.2 i) (mulLePow_3 hG g)
    · rw [aevalEqSupport_4, aevalEqSupport_4, map_one, mul_inv_cancel₀ hdl]
  have hjacImpl : ∀ β, AlgOfSize (G^[3] g) y (matrixDet_2 X.D (ξ β)) := by
    intro β
    have hu := hvs (𝓜.primrecGtUnpair_2 (node β))
    have h1 := hph (node β)
    rw [hπ β] at h1
    rcases equivIdentityUnitsEqOneOrEq X.D (ξ β) (perm β) with h | h <;> rw [h] at h1
    · rw [eq_inv_of_mul_eq_one_right h1]
      exact algOfSize (hBGtIdentity_10 E (G g) _ _ hu hu).2.2.2.1 (by simpa using hN2)
    · have h2 : matrixDet_2 X.D (ξ β) = -(v (𝓜.primrecGtUnpair_2 (node β)))⁻¹ := by
        rw [← eq_inv_of_mul_eq_one_right h1, neg_neg]
      have hi := (hBGtIdentity_10 E (G g) _ _ hu hu).2.2.2.1
      rw [h2]
      simpa using (hBGtIdentity_10 E (G (G g)) _ _ hi hi).2.2.1
  have hsize : ∀ x ∈ 𝒢, AlgOfSize (G^[3] g) y x := by
    intro x hx
    simp only [𝒢, A₁, A₂, A₃, A₄, univImage_40, univImage_39, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with (((((⟨j, rfl⟩ | ⟨i, rfl⟩) | rfl | rfl) | ⟨f, rfl⟩) | ⟨p, rfl⟩) | ⟨β, rfl⟩)
    · exact algOfSize (hS.size.1 j) inlInr
    · exact algOfSize (hS.size.2.2 i) inlInr
    · exact algOfSize hAlgOfSizeEqBy_3 hN1
    · exact algOfSize hinv (by simpa using hN2)
    · exact algOfSize (hvs f) hN1
    · exact algOfSize (hAlgOfSizeGt p.1 p.2) inlInr
    · exact hjacImpl β
  have hcard : 𝒢.card ≤ G^[3] g := by
    have e₁ : A₁.card ≤ card γ := Finset.card_image_le.trans Finset.card_univ.le
    have e₂ : A₂.card ≤ X.s := Finset.card_image_le.trans (by simp)
    have e₃ : A₃.card ≤ 2 := Finset.card_le_two
    have e₄ : A₄.card ≤ card Φ := Finset.card_image_le.trans Finset.card_univ.le
    have e₅ : univImage_40.card ≤ card B * X.s := Finset.card_image_le.trans (by simp)
    have e₆ : univImage_39.card ≤ card B := Finset.card_image_le.trans Finset.card_univ.le
    have u₁ := Finset.card_union_le (A₁ ∪ A₂ ∪ A₃ ∪ A₄ ∪ univImage_40) univImage_39
    have lamSubmodule := Finset.card_union_le (A₁ ∪ A₂ ∪ A₃ ∪ A₄) univImage_40
    have u₃ := Finset.card_union_le (A₁ ∪ A₂ ∪ A₃) A₄
    have u₄ := Finset.card_union_le (A₁ ∪ A₂) A₃
    have u₅ := Finset.card_union_le A₁ A₂
    have hΦ : card Φ ≤ G g := by have := extInProof_2.1; omega
    have hγ : card γ + X.s ≤ g := by have := hS.card_le; omega
    have hsg : X.s ≤ g := by omega
    have hBs : card B * X.s ≤ G g * G g :=
      Nat.mul_le_mul (hB.trans (mulLePow_3 hG g)) (hsg.trans (mulLePow_3 hG g))
    have hDerivativeIdentity_2 := mulLePow_3 hG g
    have hsq := powBoundInProof_49 hG (G g)
    have h3 : G (G g) ≤ G^[3] g := by simpa using hN2
    have : (card γ + X.s) + 2 + card Φ + card B * X.s + card B ≤ (G g + 2) ^ 2 := by nlinarith
    show (A₁ ∪ A₂ ∪ A₃ ∪ A₄ ∪ univImage_40 ∪ univImage_39).card ≤ _
    omega
  refine ⟨𝒢, ⟨hcard.trans (powBoundInProof_185 hL (by norm_num) g),
    fun x hx => algOfSize (hsize x hx) (powBoundInProof_185 hL (by norm_num) g)⟩, ?_⟩
  intro g₁ δ C hg₁ hδ hC F _ _ g₂ r hg₂ hr z J hA hdisc hcJ hMulEqMulLeMulOfNonnegRight a b hsum
  have hHmonoIdentity : (g₁ : ℝ) ≤ G g₁ := by exact_mod_cast mulLePow_3 hG g₁
  have hValueNonneg : 0 < δ := by
    by_contra! h
    nlinarith [(Nat.cast_nonneg g₁ : (0 : ℝ) ≤ g₁)]
  have hLe_2 : 1 ≤ (G g₁ : ℝ) * δ := hδ.trans (mul_le_mul_of_nonneg_right hHmonoIdentity hValueNonneg.le)
  obtain ⟨e, he, hF⟩ := gate γ Φ B' X.s 𝓜 (evalEqZero_4 c) (G g₁) δ C hs elimPos hcomplete
    (mvPolynomialBoundedDegree_2 extInProof_2 (hG.1 hg₁)) hLe_2 (hC.trans hHmonoIdentity)
  have hr0 : 0 < r := by
    by_contra! h
    nlinarith [(Nat.cast_nonneg g₂ : (0 : ℝ) ≤ g₂)]
  have hr' : 1 ≤ ((G g₁ + g₂ : ℕ) : ℝ) * r := by
    refine hr.trans (mul_le_mul_of_nonneg_right ?_ hr0.le)
    exact_mod_cast Nat.le_add_left g₂ (G g₁)
  obtain ⟨ρ, hρ, hF'⟩ := hF (G g₁ + g₂) r (by omega) hr'
  have hbig : G (G g₁ + g₂) ≤ G' g₂ := by
    have h12 : g₁ ≤ g₂ := by omega
    have hsq := powBoundInProof_49 hG (G g₂)
    have hle : G g₁ + g₂ ≤ G (G g₂) := by
      have := hG.1 h12
      have := mulLePow_3 hG g₂
      nlinarith
    have h3 := powBoundInProof_185 hL (k := 3) (by norm_num) g₂
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id] at h3
    exact (hG.1 hle).trans h3
  have kInProof : 0 < ρ := by
    by_contra! h
    nlinarith [(Nat.cast_nonneg (G (G g₁ + g₂)) : (0 : ℝ) ≤ _)]
  have hGBound_2 : 1 ≤ (G' g₂ : ℝ) * ρ :=
    hρ.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hbig) kInProof.le)
  have hmem : ∀ x ∈ 𝒢, x ∈ z.A := hA
  have hc : ∀ j, c j ∈ z.A := fun j => hmem _ (by simp [𝒢, A₁])
  have hT : ∀ i, X.T i ∈ z.A := fun i => hmem _ (by simp [𝒢, A₂])
  have hValuePos_4 : ϑ ∈ z.A := hmem _ (by simp [𝒢, A₃])
  have hMulEqMatrix : (derivationInProof_2 c X.T 𝓜.dl)⁻¹ ∈ z.A := hmem _ (by simp [𝒢, A₃])
  have hvImpl : ∀ f, v f ∈ z.A := fun f => hmem _ (by simp [𝒢, A₄])
  have locInProof_63 : ∀ β, matrixDet_2 X.D (ξ β) ∈ z.A := fun β => hmem _ (by simp [𝒢, univImage_39])
  obtain ⟨hMulEqMulMem_2, hDerivationIdentity_20⟩ := derivationIdentity_24 z c X.T hc hT 𝓜.dl
  have hDualIdentity : derivationInProof_2 (z.val ∘ c) (z.val ∘ X.T) 𝓜.dl ≠ 0 := by
    rw [← hDerivationIdentity_20]
    intro h0
    have h1 := algebraMapInProof_2 z hMulEqMulMem_2 hMulEqMatrix
    rw [mul_inv_cancel₀ hdl, valuationEqOne, h0, zero_mul] at h1
    exact one_ne_zero h1
  have hsatImpl : AevalCondition_2 (evalEqZero_4 c) (z.val ∘ c) := by
    intro f hf
    rw [← (mvPolynomialIdentity_3 z c hc f).2, (RingHom.mem_ker).1 hf, valueEqZero_2]
  have hW' : evalDerivation (z.val ∘ c) (z.val ∘ X.T) (z.val ϑ) 𝓜.W = 0 := by
    rw [← (elimIdentitySubtypeMem z c X.T hc hT ϑ hValuePos_4 𝓜.W).2, hW, valueEqZero_2]
  have hElimIdentity_8 : ∀ f, derivationInProof_2 (z.val ∘ c) (z.val ∘ X.T) 𝓜.dl * (z.val ∘ v) f =
      evalDerivation (z.val ∘ c) (z.val ∘ X.T) (z.val ϑ) (𝓜.el f) := by
    intro f
    rw [← hDerivationIdentity_20, ← (elimIdentitySubtypeMem z c X.T hc hT ϑ hValuePos_4 (𝓜.el f)).2, ← hOneIdentity_13 f, Function.comp_apply,
      algebraMapInProof_2 z hMulEqMulMem_2 (hvImpl f)]
  have hj : ∀ β, (z.val (v (𝓜.primrecGtUnpair_2 (node β))))⁻¹ = z.val (matrixDet_2 X.D (ξ β)) ∨
      (z.val (v (𝓜.primrecGtUnpair_2 (node β))))⁻¹ = -z.val (matrixDet_2 X.D (ξ β)) := by
    intro β
    have h1 := hph (node β)
    rw [hπ β] at h1
    rcases equivIdentityUnitsEqOneOrEq X.D (ξ β) (perm β) with h | h <;> rw [h] at h1
    · left
      apply inv_eq_of_mul_eq_one_right
      rw [← algebraMapInProof_2 z (hvImpl _) (locInProof_63 β), h1, valuationEqOne]
    · right
      apply inv_eq_of_mul_eq_one_right
      rw [← mapNegNegMemEq z (locInProof_63 β), ← algebraMapInProof_2 z (hvImpl _) (neg_mem (locInProof_63 β)), h1, valuationEqOne]
  have hw : ∀ (p : AbsoluteValue F ℝ) β,
      p (z.val (v (𝓜.primrecGtUnpair_2 (node β))))⁻¹ = p (z.val (matrixDet_2 X.D (ξ β))) := by
    intro p β
    rcases hj β with h | h <;> rw [h]
    exact p.map_neg _
  have hInfinitePlace_6 : ∀ (p : InfinitePlace F) β,
      p (z.val (v (𝓜.primrecGtUnpair_2 (node β))))⁻¹ = p (z.val (matrixDet_2 X.D (ξ β))) := fun p β => hw p.1 β
  have hFinitePlace_6 : ∀ (p : FinitePlace F) β,
      p (z.val (v (𝓜.primrecGtUnpair_2 (node β))))⁻¹ = p (z.val (matrixDet_2 X.D (ξ β))) := fun p β => hw p.1 β
  have hcondImpl : ∀ (p : FinitePlace F) β,
      (∃ i, p (z.val (v (𝓜.fr (node β) i))) ≠ 1) ↔ ∃ i, p (z.val (ξ β i)) ≠ 1 := by
    intro p β
    have h : ∀ i, v (𝓜.fr (node β) i) = ξ β (perm β i) := fun i => congrFun (hπ β) i
    simp only [h]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨_, hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨(perm β).symm i, by simpa using hi⟩
  have hsum' : infinitePlaceMult (fun β => (z.val (v (𝓜.primrecGtUnpair_2 β)))⁻¹) (fun β i => z.val (v (𝓜.fr β i))) (node ∘ a)
      (node ∘ b) = infinitePlaceMult (fun β => z.val (matrixDet_2 X.D (ξ β))) (fun β i => z.val (ξ β i)) a b := by
    unfold infinitePlaceMult
    congr 1
    · refine Finset.sum_congr rfl fun p _ => ?_
      simp only [Function.comp_apply]
      rw [hInfinitePlace_6]
    · refine finsum_congr fun p => ?_
      simp only [Function.comp_apply]
      rw [hFinitePlace_6]
      congr 1
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd ((hcondImpl p (b p)).1 h1) h2
      · exact absurd ((hcondImpl p (b p)).2 h2) h1
      · rfl
  have hPowLeJ_5 := ((hSLImpl F).2 (G' g₂))
  have hModularFormIdentity : logFinrank (G (G g₁ + g₂)) F ≤ ρ * J :=
    (((hSLImpl F).2 (G (G g₁ + g₂))).2.2 (G' g₂) hbig).trans
      (zLeMul kInProof.le (by linarith [hPowLeJ_5.1]) hGBound_2 (by rw [← hPowLeJ_5.2.1]; exact hdisc))
  have hrel := hF' F J (z.val ∘ c) (z.val ∘ X.T) (z.val ϑ) (z.val ∘ v) hModularFormIdentity hsatImpl
    (fun j => zLeMul kInProof.le (valueNonneg_2 _) hGBound_2 (hcJ j)) (hMulEqMulLeMulOfNonnegRight _ (by simp [𝒢, A₃]))
    (fun f => hMulEqMulLeMulOfNonnegRight _ (by simp [𝒢, A₄])) hDualIdentity hW' hElimIdentity_8 (node ∘ a) (node ∘ b) (hsum.trans_eq hsum'.symm)
  refine arithmeticOne hrel (he.trans ?_)
  have h2 := powBoundInProof_185 hL (k := 2) (by norm_num) g₁
  simpa using h2

end Arithmetic.AllDegreesForm.UniformVojtaSteps.ExplicitInequalitiesImpl
