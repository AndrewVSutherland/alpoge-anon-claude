module
public import P.EffectiveVojtaInequality.FunctionFieldDerivations.Sized
import P.EffectiveVojtaInequality.FunctionFieldDerivations.ModelGate

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.Field
open AbcStatement NumberField MvPolynomial Module Arithmetic.V.MvPolynomialPolynomialRootClsData
open Arithmetic.WittVectorMethod.Core (ModelInProof)
open Fintype (card)

section Bounds
variable {G G' : ℕ → ℕ}

private theorem bStrictBound (hG : ValuationCondition G) (b : ℕ) : b < G b := by
  have h1 : b + 2 < (b + 2) ^ (b + 2) := Nat.lt_pow_self (by omega)
  have := hG.2 b
  omega

private theorem powBoundInProof_49 (hG : ValuationCondition G) (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

private theorem powBoundInProof_6 (hG : ValuationCondition G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  refine monotone_nat_of_le_succ (f := fun n => G^[n] b) (fun n => ?_) h
  rw [Function.iterate_succ_apply']
  exact (bStrictBound hG _).le

private theorem powBoundHGGLe_2 (hGG' : Lift G G') (b : ℕ) : G (G (G b)) ≤ G' b :=
  (powBoundInProof_6 hGG'.1 (by norm_num : 3 ≤ 99) b).trans (hGG'.2 b)

private theorem powBoundHGGLe (hGG' : Lift G G') (b : ℕ) : G (G b) ≤ G' b :=
  (powBoundInProof_6 hGG'.1 (by norm_num : 2 ≤ 99) b).trans (hGG'.2 b)

private theorem addBound_721 (hG : ValuationCondition G) {a b : ℕ} (h : a ≤ b) : G (G a + b) ≤ G (G (G b)) := by
  apply hG.1
  have h1 := powBoundInProof_49 hG (G b)
  have h2 := hG.1 h
  have h3 := bStrictBound hG b
  nlinarith

end Bounds

section PairFilterLogUpdateCommData

private theorem boundedDegree {σ : Type} {a b : ℕ} (h : a ≤ b) {P : MvPolynomial σ ℤ}
    (hP : Bounded a P) : Bounded b P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem boundedDegree_7 {σ : Type} {a b : ℕ} (h : a ≤ b)
    {q : Polynomial (MvPolynomial σ ℤ)} (hq : NatDegreeBoundedDegreeCondition a q) : NatDegreeBoundedDegreeCondition b q :=
  ⟨hq.1.trans h, fun k => boundedDegree h (hq.2 k)⟩

private theorem algOfSize {τ K : Type} [CommRing K] {y : τ → K} {x : K} {a b : ℕ} (h : a ≤ b)
    (hx : AlgOfSize a y x) : AlgOfSize b y x := by
  obtain ⟨H, hH, hb, h0⟩ := hx
  exact ⟨H, hH, boundedDegree h hb, h0⟩

private theorem mvPolynomialBoundedDegree_2 {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s a b : ℕ}
    (h : a ≤ b) {𝓜 : ModelInProof γ s Φ B} (hM : CardBoundedDegreeCondition a 𝓜) : CardBoundedDegreeCondition b 𝓜 :=
  ⟨hM.1.trans h, boundedDegree h hM.2.1, boundedDegree_7 h hM.2.2.1,
    fun f => boundedDegree_7 h (hM.2.2.2.1 f), fun β => boundedDegree h (hM.2.2.2.2 β)⟩

private theorem arithmeticOne {σ F : Type} [Field F] [NumberField F] {a b : ℕ} {r : ℝ}
    {t : σ → F} (h : a ≤ b) (ht : MvPolynomialAevalCondition_2 a r t) : MvPolynomialAevalCondition_2 b r t := by
  obtain ⟨H, h0, hd, hc, he⟩ := ht
  exact ⟨H, h0, hd.trans h, hc, he⟩

private theorem boundedDegreeMvPolynomial_2 {σ : Type} (g : ℕ) : Bounded g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  simpa [support_one] using Nat.one_le_two_pow

private theorem aevalEqDerivation_8 {γ ι K : Type} [CommRing K] (c : γ → K) (x : ι → K)
    (f : MvPolynomial (γ ⊕ ι) ℤ) : aeval (Sum.elim c x) f = derivationInProof_2 c x f := by
  rw [aeval_def, algebraMap_int_eq]
  rfl

end PairFilterLogUpdateCommData

private theorem valueNonneg_2 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem logNonneg_6 (F : Type) [Field F] [NumberField F] :
    0 ≤ 1 + Real.log |(discr F : ℝ)| := by
  have : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  linarith [Real.log_nonneg this]

private theorem zLeMul {a b x ρ J : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hρ : 1 ≤ a * ρ)
    (hab : a ≤ b) (hJImpl : b * x ≤ J) : x ≤ ρ * J := by
  have kInProof : 0 ≤ ρ := by nlinarith
  nlinarith [mul_nonneg hx (sub_nonneg.2 hρ), mul_nonneg (mul_nonneg (sub_nonneg.2 hab) kInProof) hx,
    mul_le_mul_of_nonneg_left hJImpl kInProof]

theorem hGGBGt : LiftEffectiveFormCondition := by
  intro G G' hGG' bGt model gate g X τ γ ι _ _ _ y c w hS hs B _ ξ hB hξ reflInProof_10
  classical
  have hG := hGG'.1
  obtain ⟨Φ, B', _, _, 𝓜, ϑ, v, hbdImpl, hValuePos_4, hvImpl, elimPos, hcomplete, hdl, hW, hOneIdentity_13, hph, hfr⟩ :=
    model g X τ γ ι y c w hS hs B ξ hB hξ reflInProof_10
  choose node perm hπ using hfr
  let E : FieldCharZeroCharZeroQuotData := { K := X.K, τ := τ, y := y, indep := hS.indep }
  have hg0 := bStrictBound hG g
  have hg1 := bStrictBound hG (G g)
  have hg2 := bStrictBound hG (G (G g))
  have hjacImpl : ∀ β, matrixDet_2 X.D (ξ β) = (v (𝓜.primrecGtUnpair_2 (node β)))⁻¹ ∨
      matrixDet_2 X.D (ξ β) = -(v (𝓜.primrecGtUnpair_2 (node β)))⁻¹ := by
    intro β
    have h1 := hph (node β)
    rw [hπ β] at h1
    have h2 := eq_inv_of_mul_eq_one_right h1
    rcases equivIdentityUnitsEqOneOrEq X.D (ξ β) (perm β) with h | h <;> rw [h] at h2
    · exact Or.inl h2
    · exact Or.inr (by rw [← h2, neg_neg])
  have hAlgOfSizeEqBy_20 : AlgOfSize (G (G g)) y (derivationInProof_2 c X.T 𝓜.dl)⁻¹ := by
    refine (bGt.2.1 E (G g) (γ ⊕ Fin X.s)).1 (Sum.elim c X.T) _ (fun l => ?_)
      ⟨1, 𝓜.dl, boundedDegreeMvPolynomial_2 _, hbdImpl.2.1, by rwa [aevalEqDerivation_8], ?_⟩
    · rcases l with j | i
      · exact algOfSize hg0.le (hS.size.1 j)
      · exact algOfSize hg0.le (hS.size.2.2 i)
    · rw [aevalEqDerivation_8, map_one, mul_inv_cancel₀ hdl]
  have hAlgOfSizeIdentity_15 : ∀ β, AlgOfSize (G (G (G g))) y (matrixDet_2 X.D (ξ β)) := by
    intro β
    have hi := (bGt.1 E (G g) _ _ (hvImpl (𝓜.primrecGtUnpair_2 (node β))) (hvImpl (𝓜.primrecGtUnpair_2 (node β)))).2.2.2.1
    rcases hjacImpl β with h | h <;> rw [h]
    · exact algOfSize hg2.le hi
    · exact (bGt.1 E (G (G g)) _ _ hi hi).2.2.1
  let f : γ ⊕ Fin X.s ⊕ Bool ⊕ Φ ⊕ (B × Fin X.s) ⊕ B → X.K :=
    Sum.elim c <| Sum.elim X.T <| Sum.elim (fun t => bif t then ϑ else (derivationInProof_2 c X.T 𝓜.dl)⁻¹) <|
      Sum.elim v <| Sum.elim (fun p => ξ p.1 p.2) fun β => matrixDet_2 X.D (ξ β)
  let 𝒢 := Finset.univ.image f
  have hm : ∀ i, f i ∈ 𝒢 := fun i => Finset.mem_image_of_mem f (Finset.mem_univ i)
  have hcard : 𝒢.card ≤ G' g := by
    have h1 : 𝒢.card ≤ card γ + (X.s + (2 + (card Φ + (card B * X.s + card B)))) :=
      Finset.card_image_le.trans_eq (by simp [Fintype.card_sum, Fintype.card_prod])
    have hs' : card γ + X.s ≤ g := by have := hS.card_le; omega
    have hsg : X.s ≤ g := by omega
    have hΦ : card Φ ≤ G g := by have := hbdImpl.1; omega
    have hBs : card B * X.s ≤ g * g := Nat.mul_le_mul hB hsg
    have q1Impl := powBoundInProof_49 hG g
    have q2Impl := powBoundInProof_49 hG (G g)
    have q3Impl := powBoundHGGLe hGG' g
    nlinarith
  have hupImpl : ∀ {a : ℕ} {x : X.K}, a ≤ G (G (G g)) → AlgOfSize a y x → AlgOfSize (G' g) y x :=
    fun h hx => algOfSize (h.trans (powBoundHGGLe_2 hGG' g)) hx
  have hsize : ∀ x ∈ 𝒢, AlgOfSize (G' g) y x := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    rcases i with j | i | t | f | ⟨β, i⟩ | β
    · exact hupImpl (by omega) (hS.size.1 j)
    · exact hupImpl (by omega) (hS.size.2.2 i)
    · cases t
      · exact hupImpl (by omega) hAlgOfSizeEqBy_20
      · exact hupImpl (by omega) hValuePos_4
    · exact hupImpl (by omega) (hvImpl f)
    · exact hupImpl (by omega) (hξ β i)
    · exact hupImpl le_rfl (hAlgOfSizeIdentity_15 β)
  refine ⟨𝒢, ⟨hcard, hsize⟩, fun g₁ δ C hg₁ hδ hC F _ _ g₂ r hg₂ hr z J hA hdisc hcJ hcardHsize_2 a b hsum =>
    ?_⟩
  have hValueNonneg : 0 < δ := by
    by_contra h
    nlinarith [(Nat.cast_nonneg g₁ : (0 : ℝ) ≤ g₁)]
  have hr0 : 0 < r := by
    by_contra h
    nlinarith [(Nat.cast_nonneg g₂ : (0 : ℝ) ≤ g₂)]
  have hFInProof : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  obtain ⟨e, he, hF⟩ := gate γ Φ B' X.s 𝓜 (evalEqZero_4 c) (G g + g₁) δ C hs elimPos hcomplete
    (mvPolynomialBoundedDegree_2 (by omega) hbdImpl) (by push_cast; nlinarith) (by push_cast; linarith)
  obtain ⟨ρ, hρ, hF⟩ := hF (finrank ℚ F) (G g + g₂) r (by omega) (by push_cast; nlinarith)
  have hAckBoundEqMulLeOfLeOneLeft : ∀ {x : ℝ}, 0 ≤ x → G' g₂ * x ≤ J → x ≤ ρ * J := fun hx hJImpl =>
    zLeMul hx (Nat.cast_nonneg _) hρ
      (by exact_mod_cast (addBound_721 hG (by omega : g ≤ g₂)).trans (powBoundHGGLe_2 hGG' g₂)) hJImpl
  have hc : ∀ j, c j ∈ z.A := fun j => hA _ (hm (.inl j))
  have hT : ∀ i, X.T i ∈ z.A := fun i => hA _ (hm (.inr (.inl i)))
  have hInrIdentity_37 : ϑ ∈ z.A := hA _ (hm (.inr (.inr (.inl true))))
  have hinv : (derivationInProof_2 c X.T 𝓜.dl)⁻¹ ∈ z.A := hA _ (hm (.inr (.inr (.inl false))))
  have algebraMapInProof_153 : ∀ f, v f ∈ z.A := fun f => hA _ (hm (.inr (.inr (.inr (.inl f)))))
  have hL : ∀ β, matrixDet_2 X.D (ξ β) ∈ z.A := fun β => hA _ (hm (.inr (.inr (.inr (.inr (.inr β))))))
  obtain ⟨hMulEqMulMem_2, hDerivationIdentity_20⟩ := derivationIdentity_24 z c X.T hc hT 𝓜.dl
  have hDualIdentity : derivationInProof_2 (z.val ∘ c) (z.val ∘ X.T) 𝓜.dl ≠ 0 := by
    rw [← hDerivationIdentity_20]
    intro h0
    have h1 := algebraMapInProof_2 z hMulEqMulMem_2 hinv
    rw [mul_inv_cancel₀ hdl, valuationEqOne, h0, zero_mul] at h1
    exact one_ne_zero h1
  have hsatImpl : AevalCondition_2 (evalEqZero_4 c) (z.val ∘ c) := by
    intro f hf
    rw [← (mvPolynomialIdentity_3 z c hc f).2, (RingHom.mem_ker).1 hf, valueEqZero_2]
  have hW' : evalDerivation (z.val ∘ c) (z.val ∘ X.T) (z.val ϑ) 𝓜.W = 0 := by
    rw [← (elimIdentitySubtypeMem z c X.T hc hT ϑ hInrIdentity_37 𝓜.W).2, hW, valueEqZero_2]
  have hElimIdentity_8 : ∀ f, derivationInProof_2 (z.val ∘ c) (z.val ∘ X.T) 𝓜.dl * (z.val ∘ v) f =
      evalDerivation (z.val ∘ c) (z.val ∘ X.T) (z.val ϑ) (𝓜.el f) := by
    intro f
    rw [← hDerivationIdentity_20, ← (elimIdentitySubtypeMem z c X.T hc hT ϑ hInrIdentity_37 (𝓜.el f)).2, ← hOneIdentity_13 f, Function.comp_apply,
      algebraMapInProof_2 z hMulEqMulMem_2 (algebraMapInProof_153 f)]
  have hj : ∀ β, (z.val (v (𝓜.primrecGtUnpair_2 (node β))))⁻¹ = z.val (matrixDet_2 X.D (ξ β)) ∨
      (z.val (v (𝓜.primrecGtUnpair_2 (node β))))⁻¹ = -z.val (matrixDet_2 X.D (ξ β)) := by
    intro β
    have h1 := hph (node β)
    rw [hπ β] at h1
    rcases equivIdentityUnitsEqOneOrEq X.D (ξ β) (perm β) with h | h <;> rw [h] at h1
    · left
      apply inv_eq_of_mul_eq_one_right
      rw [← algebraMapInProof_2 z (algebraMapInProof_153 _) (hL β), h1, valuationEqOne]
    · right
      apply inv_eq_of_mul_eq_one_right
      rw [← mapNegNegMemEq z (hL β), ← algebraMapInProof_2 z (algebraMapInProof_153 _) (neg_mem (hL β)), h1, valuationEqOne]
  have hw : ∀ (w : AbsoluteValue F ℝ) β,
      w (z.val (v (𝓜.primrecGtUnpair_2 (node β))))⁻¹ = w (z.val (matrixDet_2 X.D (ξ β))) := by
    intro w β
    rcases hj β with h | h <;> rw [h]
    exact w.map_neg _
  have hInfinitePlace_6 : ∀ (p : InfinitePlace F) β,
      p (z.val (v (𝓜.primrecGtUnpair_2 (node β))))⁻¹ = p (z.val (matrixDet_2 X.D (ξ β))) := fun p β => hw p.1 β
  have hFinitePlace_6 : ∀ (p : FinitePlace F) β,
      p (z.val (v (𝓜.primrecGtUnpair_2 (node β))))⁻¹ = p (z.val (matrixDet_2 X.D (ξ β))) := fun p β => hw p.1 β
  have hcondImpl : ∀ (w : FinitePlace F) β,
      (∃ i, w (z.val (v (𝓜.fr (node β) i))) ≠ 1) ↔ ∃ i, w (z.val (ξ β i)) ≠ 1 := by
    intro w β
    have h : ∀ i, v (𝓜.fr (node β) i) = ξ β (perm β i) := fun i => congrFun (hπ β) i
    simp only [h]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨_, hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨(perm β).symm i, by simpa using hi⟩
  have hsum' : infinitePlaceMult (fun β => (z.val (v (𝓜.primrecGtUnpair_2 β)))⁻¹) (fun β i => z.val (v (𝓜.fr β i)))
      (node ∘ a) (node ∘ b) =
        infinitePlaceMult (fun β => z.val (matrixDet_2 X.D (ξ β))) (fun β i => z.val (ξ β i)) a b := by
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
  refine arithmeticOne (he.trans ((addBound_721 hG hg₁).trans (powBoundHGGLe_2 hGG' g₁))) ?_
  exact hF F rfl J (z.val ∘ c) (z.val ∘ X.T) (z.val ϑ) (z.val ∘ v)
    (hAckBoundEqMulLeOfLeOneLeft (logNonneg_6 F) hdisc) hsatImpl (fun j => hAckBoundEqMulLeOfLeOneLeft (valueNonneg_2 _) (hcJ j))
    (hcardHsize_2 _ (hm (.inr (.inr (.inl true)))))
    (fun f => hcardHsize_2 _ (hm (.inr (.inr (.inr (.inl f)))))) hDualIdentity hW' hElimIdentity_8 (node ∘ a) (node ∘ b)
    (hsum.trans_eq hsum'.symm)

end Arithmetic.V.EffectiveForm.Field
