import P.BombieriLangHeights.ExplicitTowerBounds.Depth
import P.VarietiesOverNumberFields.PlacesAndVarieties.NormLeBound

noncomputable section
namespace Arithmetic.TowerFactorials
open AbcStatement NumberField MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SharpForm Arithmetic.ExplicitHeights Arithmetic.DivisorialModels Real
open Arithmetic.CompleteVarieties Height
open Arithmetic.WittVectorMethod.NumberFieldSide (MatrixDerivationCondition)

namespace TowerFactorialSizeCondition

private theorem nLtPow (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; omega

private theorem sizeBound_2 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h)

private theorem towerEqPow (x : ℕ) : tower 2 x = 2 ^ 2 ^ x := rfl

private theorem addLeDepth (g : ℕ) : g + 1 ≤ depth g := by
  have h : g + 1 ≤ 10 ^ 24 * (g + 2) ^ 2 := by
    have h1 : g + 1 ≤ (g + 2) ^ 2 := by nlinarith
    exact h1.trans (Nat.le_mul_of_pos_left _ (by positivity))
  rw [depth, towerEqPow]
  generalize 10 ^ 24 * (g + 2) ^ 2 = y at h
  exact h.trans ((nLtPow y).le.trans (nLtPow _).le)

private theorem gLeSize_2 (g : ℕ) : g ≤ size (depth g) := by
  have h := addLeDepth g
  unfold size
  generalize depth g = D at h ⊢
  exact (by omega : g ≤ D).trans ((nLtPow D).le.trans (nLtPow _).le)

private theorem powBoundInProof_1151 (D c : ℕ) (hc : 1 ≤ c) : D + c ^ 3 ≤ 2 ^ (2 ^ 2 ^ (D + c ^ 2) + 1) := by
  have hc2Impl : c ≤ c ^ 2 := by nlinarith
  have hDrestrict : D ≤ D * c := Nat.le_mul_of_pos_right _ hc
  have h0 : D + c ^ 3 ≤ (D + c ^ 2) * c := by nlinarith
  generalize hm : D + c ^ 2 = m at h0
  have h1 : D + c ^ 3 ≤ m * m := h0.trans (Nat.mul_le_mul_left _ (by omega))
  have h2 : m * m < 2 ^ (m + m) := by rw [pow_add]; exact Nat.mul_self_lt_mul_self (nLtPow m)
  have h3 : m + m ≤ 2 ^ 2 ^ m + 1 := by
    have a := nLtPow m
    have b : 2 ^ (m + 1) ≤ 2 ^ 2 ^ m := Nat.pow_le_pow_right two_pos a
    rw [pow_succ] at b
    omega
  exact h1.trans (h2.le.trans (Nat.pow_le_pow_right two_pos h3))

private theorem depthLeCount (g : ℕ) : depth g + dimInProof (g + 1) 3 ≤ countImpl g := by
  unfold countImpl sizeDepth_2 dimInProof size
  exact powBoundInProof_1151 _ _ (by omega)

private theorem depthLeSizeDepth (g : ℕ) : 2 ^ (depth g + dimInProof (g + 1) 2) ≤ sizeDepth_2 g := by
  unfold sizeDepth_2 size
  exact (nLtPow _).le

private theorem sizeLeSizeDepth (g n : ℕ) (hn : n ≤ g + 1) : (size (depth g) + 2) ^ (n + 3) ≤ sizeDepth_2 g := by
  unfold sizeDepth_2 size dimInProof
  generalize depth g = D
  generalize hc : 1000 * (g + 1 + 1) = c
  have hS : 1 ≤ 2 ^ D := Nat.one_le_two_pow
  have hPowEqLeRfl : 2 ≤ 2 ^ 2 ^ D := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ 2 ^ D := Nat.pow_le_pow_right two_pos hS
  have hb : 2 ^ 2 ^ D + 2 ≤ 2 ^ (2 ^ D + 1) := by rw [pow_succ]; omega
  have hc2Impl : 2 * (g + 4) ≤ 2 ^ c ^ 2 := by
    have h1 : 2 * (g + 4) ≤ c := by omega
    have h2 : c ≤ c ^ 2 := by nlinarith
    exact h1.trans (h2.trans (nLtPow _).le)
  calc (2 ^ 2 ^ D + 2) ^ (n + 3) ≤ (2 ^ (2 ^ D + 1)) ^ (n + 3) := Nat.pow_le_pow_left hb _
    _ = 2 ^ ((2 ^ D + 1) * (n + 3)) := by rw [← pow_mul]
    _ ≤ 2 ^ 2 ^ (D + c ^ 2) := by
      apply Nat.pow_le_pow_right two_pos
      rw [pow_add]
      calc (2 ^ D + 1) * (n + 3) ≤ (2 * 2 ^ D) * (g + 4) := Nat.mul_le_mul (by omega) (by omega)
        _ = 2 ^ D * (2 * (g + 4)) := by ring
        _ ≤ 2 ^ D * 2 ^ c ^ 2 := Nat.mul_le_mul_left _ hc2Impl

private theorem sizeLeSizeDepth_2 (g n : ℕ) (hn : n ≤ g + 1) : n * (size (depth g) + 1) ≤ 2 ^ sizeDepth_2 g := by
  have h := sizeLeSizeDepth g n hn
  generalize size (depth g) = s at h ⊢
  generalize sizeDepth_2 g = β at h ⊢
  have h1 : n ≤ (s + 2) ^ n := (nLtPow n).le.trans (Nat.pow_le_pow_left (by omega) n)
  have h2 : s + 1 ≤ (s + 2) ^ 3 := (Nat.le_succ _).trans (Nat.le_self_pow (by norm_num) _)
  calc n * (s + 1) ≤ (s + 2) ^ n * (s + 2) ^ 3 := Nat.mul_le_mul h1 h2
    _ = (s + 2) ^ (n + 3) := (pow_add _ _ _).symm
    _ ≤ β := h
    _ ≤ 2 ^ β := (nLtPow β).le

private theorem boundedDegreeIff_4 {σ : Type} {b : ℕ} {P : MvPolynomial σ ℤ} : MatrixDerivationCondition 2 b P ↔ Bounded b P :=
  ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

private theorem boundedDegree {σ : Type} {b b' : ℕ} (h : b ≤ b') {P : MvPolynomial σ ℤ} (hP : Bounded b P) :
    Bounded b' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem sizedInProof_16 {σ K : Type} [CommRing K] {y : σ → K} {f : K} {b L : ℕ} (hb : b ≤ size L)
    (h : AlgOfSize b y f) : SizedImpl 2 L y f :=
  let ⟨H, hH, hB, hvImpl⟩ := h
  ⟨H, hH, boundedDegreeIff_4.2 (boundedDegree hb hB), hvImpl⟩

private theorem exceptionalSize {F : Type} [Field F] (𝒢 : Germ F) {a L k : ℕ} (hs : 𝒢.s ≤ a) (hALeL : a ≤ L)
    (h : ¬ 𝒢.IntermediateFieldValMaskMaskData a 2 L k) : Exceptional (size (L + dimInProof a k)) (𝒢.z.val ∘ 𝒢.T) := by
  unfold Germ.IntermediateFieldValMaskMaskData at h
  push_neg at h
  obtain ⟨H, hH, hS, hvImpl⟩ := h hs hALeL le_rfl
  exact ⟨H, hH, boundedDegreeIff_4.1 hS, hvImpl⟩

private theorem boundEqOne {F : Type} [Field F] [NumberField F] (w : Place F) : w.bound 1 = 1 := by
  have h : w.norm (((1 : ℕ+) : ℕ) : F) = 1 := by
    rw [PNat.one_coe, Nat.cast_one]
    have h0 : w.norm (1 : F) ≠ 0 := fun h0 => one_ne_zero ((NumberFieldPlaceCondition.normIff_4 w 1).1 h0)
    have h1 := NumberFieldPlaceCondition.normIdentity_13 w 1 1
    rw [mul_one] at h1
    exact mul_left_cancel₀ h0 (h1.symm.trans (mul_one _).symm)
  simp only [Place.bound, h, inv_one, max_self]

private theorem valuationEqOne {K F : Type} [Field K] [Field F] (z : PointImpl K F) : z.val 1 = 1 := by
  unfold PointImpl.val
  rw [dif_pos z.A.one_mem]
  exact map_one z.φ

private theorem pairMatrixEq (P : Pair) (u : Fin P.n → P.K) : matrixDet_2 (fun i => P.aevalEqPolynomial i) u = P.matrixDet u := by
  unfold matrixDet_2 Pair.matrixDet
  rw [← Matrix.det_transpose]
  rfl

private theorem logHeightLeFinrank_5 {F : Type} [Field F] [NumberField F] (P : Pair) (z : PointImpl P.K F) (b : Fin (P.M + 1)) :
    logHeight₁ (z.val (P.x b)) ≤ logHeight (z.val ∘ P.x) := by
  rw [logHeight₁_eq_logHeight]
  have h : ![z.val (P.x b), 1] = (z.val ∘ P.x) ∘ ![b, 0] := by
    ext k
    fin_cases k
    · rfl
    · simp [P.x_zero, valuationEqOne]
  rw [h]
  exact logHeight_comp_le _ _

def idealIdentity_6 (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (hT : IsTranscendenceBasis ℚ (P.x ∘ T)) (hD : HeightBounds.ArithmeticEffectiveFormCondition P T)
    {F : Type} [Field F] (z : PointImpl P.K F) (hloc : EffectiveLogDerivatives.SubmonoidEtaleCoordinatesIsOpenData z) (hValuationIdentity : Subfield.closure (z.A : Set P.K) = ⊤)
    (hmem : ∀ b, P.x b ∈ z.A) : Germ F where
  K := P.K
  s := P.n
  T := P.x ∘ T
  basis := hT
  D i := P.aevalEqPolynomial i
  dual i j := by
    show P.aevalEqPolynomial i (P.x (T j)) = _
    rw [hD j i]
    by_cases hij : i = j
    · simp [hij]
    · simp [hij, Ne.symm hij]
  z := z
  isLocal := hloc
  mvPolynomialEqEval := hValuationIdentity
  mem i := hmem (T i)

end TowerFactorialSizeCondition

open TowerFactorialSizeCondition in
theorem hPdimTErr : TowerFactorials.TowerFactorialSizeCondition := by
  intro _ hSR hPdimT hCe indepInProof_39 e err errInProof_15 g P T naturalInProof_44 logHeightInProof_8 finrankInProof_22 F _ _ y hy
  obtain ⟨z, hzAImpl, hzx, hloc, hValuationIdentity⟩ := indepInProof_39 P.K F (Fin (P.M + 1)) P.x y P.hIntermediateFieldEqTop hy
  let 𝒢 := idealIdentity_6 P T naturalInProof_44.1 finrankInProof_22 z hloc hValuationIdentity hzAImpl
  have hvalImpl : 𝒢.z.val ∘ 𝒢.T = y ∘ T := funext fun i => congrFun hzx (T i)
  have hn : P.n ≤ g + 1 := naturalInProof_44.2.1
  have hDiscrEqOne := addLeDepth g
  have hDrestrict : depth g ≤ countImpl g := (Nat.le_add_right _ _).trans (depthLeCount g)
  by_cases hR3 : 𝒢.IntermediateFieldValMaskMaskData (g + 1) 2 (depth g) 3
  swap
  · left
    obtain ⟨H, hH, hB, hvImpl⟩ := exceptionalSize 𝒢 hn hDiscrEqOne hR3
    refine ⟨H, hH, boundedDegree ?_ hB, hvalImpl ▸ hvImpl⟩
    exact (sizeBound_2 ((depthLeCount g).trans (Nat.le_succ _))).trans (Nat.le_add_left _ _)
  by_cases hR0Impl : 𝒢.IntermediateFieldValMaskMaskData (countImpl g) 2 (countImpl g) 0
  swap
  · left
    obtain ⟨H, hH, hB, hvImpl⟩ := exceptionalSize 𝒢 (hn.trans (hDiscrEqOne.trans hDrestrict)) le_rfl hR0Impl
    exact ⟨H, hH, boundedDegree (Nat.le_add_left _ _) hB, hvalImpl ▸ hvImpl⟩
  obtain ⟨hfin, hcard⟩ := hCe P.K (Fin P.n) (size (depth g)) (P.x ∘ T) logHeightInProof_8.2.1
  rw [Fintype.card_fin] at hcard
  have hcardImpl := hcard.trans (Nat.pow_le_pow_right two_pos (sizeLeSizeDepth g P.n hn))
  have hreg : ∀ f, AlgOfSize (size (depth g)) (P.x ∘ T) f → 𝒢.CoeffEvalCondition 2 (depth g) f := fun f hf =>
    hSR F (Fin (P.M + 1)) 𝒢 (g + 1) 2 (depth g) P.x hR3
      (fun b => ⟨hzAImpl b, sizedInProof_16 (gLeSize_2 g) (logHeightInProof_8.2.2.1 b)⟩) P.hIntermediateFieldEqTop f
      (sizedInProof_16 le_rfl hf)
  rcases errInProof_15 F 𝒢 (g + 1) (g + 1) (depth g) (sizeDepth_2 g) hfin.toFinset hn hR3 (depthLeSizeDepth g)
    (by have h := Set.ncard_eq_toFinset_card _ hfin; rw [h] at hcardImpl; exact hcardImpl)
    (fun u hu => hreg u ((Set.Finite.mem_toFinset hfin).1 hu)) with hEx | hLinearIndependentGt
  · left
    obtain ⟨H, hH, hB, hvImpl⟩ := hEx
    exact ⟨H, hH, boundedDegree (Nat.le_add_right _ _) hB, hvalImpl ▸ hvImpl⟩
  right
  refine ⟨z, hzx, ⟨fun f hf => (hreg f hf).1, ?_, ?_⟩⟩
  · intro A B hAB hO w hw
    have hAs : A ⊆ {f | AlgOfSize (size (depth g)) (P.x ∘ T) f} := fun x hx => hAB x (Or.inl hx)
    have hBs : B ⊆ {f | AlgOfSize (size (depth g)) (P.x ∘ T) f} := fun x hx => hAB x (Or.inr hx)
    letI := (hfin.subset hAs).fintype
    letI := (hfin.subset hBs).fintype
    have hCNotMemAdjoin : Fintype.card A ≤ 2 ^ sizeDepth_2 g := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      exact (Set.ncard_le_ncard hAs hfin).trans hcardImpl
    have hCBound_2 : Fintype.card B ≤ 2 ^ sizeDepth_2 g := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      exact (Set.ncard_le_ncard hBs hfin).trans hcardImpl
    have hcnt : Fintype.card A + Fintype.card B ≤ countImpl g := by
      have : countImpl g = 2 ^ sizeDepth_2 g + 2 ^ sizeDepth_2 g := by rw [countImpl, pow_succ]; ring
      omega
    have hCountIdentity_3 : ∀ x, AlgOfSize (size (depth g)) (P.x ∘ T) x → 𝒢.CoeffEvalCondition 2 (countImpl g) x := fun x hx =>
      ⟨(hreg x hx).1, sizedInProof_16 (sizeBound_2 hDrestrict) hx⟩
    obtain ⟨j, -, hj⟩ := hPdimT F A B 𝒢 (countImpl g) (countImpl g) (fun x => (x : P.K)) (fun x => (x : P.K)) hR0Impl hcnt
      (fun i => hCountIdentity_3 i.1 (hAs i.2)) (fun j => hCountIdentity_3 j.1 (hBs j.2))
      (fun O hMonoConditionEqMulAction => let ⟨b, hb, h1⟩ := hO O hMonoConditionEqMulAction; ⟨⟨b, hb⟩, h1⟩) w 1
      (fun i => (hw i.1 i.2).trans (boundEqOne w).ge)
    exact ⟨j.1, j.2, hj⟩
  · intro N' ℓ hℓ hw
    have hF := hLinearIndependentGt N' ℓ hℓ fun w => by
      obtain ⟨u, ⟨hu, hJImpl⟩, hle⟩ := hw w
      have hJ' : matrixDet_2 𝒢.D u = P.matrixDet u := pairMatrixEq P u
      refine ⟨u, fun i => Finset.mem_coe.2 ((Set.Finite.mem_toFinset hfin).2 (hu i)), ?_, ?_⟩
      · rw [hJ']; exact hJImpl
      · rw [hJ']; exact hle
    have key : (1 / 2 ^ sizeDepth_2 g : ℝ) * ∑ i, logHeight₁ (𝒢.z.val (𝒢.T i)) ≤
        1 / ((size (depth g) : ℝ) + 1) * logHeight (z.val ∘ P.x) := by
      show (1 / 2 ^ sizeDepth_2 g : ℝ) * ∑ i : Fin P.n, logHeight₁ (z.val (P.x (T i))) ≤ _
      have hH0 : 0 ≤ logHeight (z.val ∘ P.x) := logHeight_nonneg _
      have hsum : ∑ i : Fin P.n, logHeight₁ (z.val (P.x (T i))) ≤ P.n * logHeight (z.val ∘ P.x) := by
        calc _ ≤ ∑ _i : Fin P.n, logHeight (z.val ∘ P.x) := Finset.sum_le_sum fun i _ => logHeightLeFinrank_5 P z (T i)
          _ = P.n * logHeight (z.val ∘ P.x) := by simp
      have hnb : (P.n : ℝ) * ((size (depth g) : ℝ) + 1) ≤ 2 ^ sizeDepth_2 g := by
        have h := Nat.cast_le (α := ℝ) |>.2 (sizeLeSizeDepth_2 g P.n hn)
        rwa [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] at h
      have h2 : (0 : ℝ) < 2 ^ sizeDepth_2 g := by positivity
      have hs1 : (0 : ℝ) < (size (depth g) : ℝ) + 1 := by
        have := Nat.cast_nonneg (α := ℝ) (size (depth g))
        linarith
      calc (1 / 2 ^ sizeDepth_2 g : ℝ) * ∑ i : Fin P.n, logHeight₁ (z.val (P.x (T i)))
          ≤ 1 / 2 ^ sizeDepth_2 g * (P.n * logHeight (z.val ∘ P.x)) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ ≤ 1 / ((size (depth g) : ℝ) + 1) * logHeight (z.val ∘ P.x) := by
          rw [one_div_mul_eq_div, one_div_mul_eq_div, div_le_div_iff₀ h2 hs1]
          calc (P.n : ℝ) * logHeight (z.val ∘ P.x) * ((size (depth g) : ℝ) + 1)
              = logHeight (z.val ∘ P.x) * ((P.n : ℝ) * ((size (depth g) : ℝ) + 1)) := by ring
            _ ≤ logHeight (z.val ∘ P.x) * 2 ^ sizeDepth_2 g := mul_le_mul_of_nonneg_left hnb hH0
    exact hF.trans (add_le_add (add_le_add key le_rfl) le_rfl)

end Arithmetic.TowerFactorials
