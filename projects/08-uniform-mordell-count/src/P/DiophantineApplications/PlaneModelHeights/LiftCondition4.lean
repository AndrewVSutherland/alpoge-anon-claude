module
public import P.DiophantineApplications.PlaneModelHeights.Height

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial Arithmetic.V Arithmetic.V.EffectiveForm AbcStatement Finset Corollaries.Curves.CardAddLePowAddPowLeTheory

section PairFilterLogUpdateCommData
variable {G : ℕ → ℕ}

private def factorialInProof_167 (g : ℕ) : ℕ := 3 * (g.factorial * (g * (g + 3) + 3) + 1)

private def corollariesCurves_27 (g : ℕ) : ℕ := g * (g + 5) + 4

private def mvPolynomialInProof_82 (g : ℕ) : ℕ := (g + 1) ^ 2 * (factorialInProof_167 g + 6)

private def factorialMvPolynomial_5 (g D : ℕ) : ℕ :=
  2 * ((2 * D).factorial + 1) + (mvPolynomialInProof_82 g * corollariesCurves_27 g) ^ (4 ^ (2 * D))

private def factorialInProof_182 (g D : ℕ) : ℕ :=
  D.factorial * (2 * (((g + 1) ^ (2 * D) + 1) * (factorialMvPolynomial_5 g D + 3)) ^ D + 1) + 1

private lemma coeffLeCard (g X : ℕ) (hX : mvPolynomialInProof_82 g ≤ X) (h1 : 1 ≤ X) :
    (g + 1) * ((g + 1) * (factorialInProof_167 g + 2 * X ^ 3 + 1) + 1 + 1) + 1 ≤ X ^ 4 := by
  have hY : 1 ≤ X ^ 3 := Nat.one_le_pow _ _ h1
  unfold mvPolynomialInProof_82 at hX
  generalize hS : factorialInProof_167 g = S at hX ⊢
  have ha : 1 ≤ g + 1 := by omega
  generalize g + 1 = a at ha hX ⊢
  generalize hY' : X ^ 3 = Y at hY
  have hMulLeMulLeftIdentity : X ^ 4 = X * Y := by rw [← hY']; ring
  rw [hMulLeMulLeftIdentity]
  have e1 : S + 2 * Y + 4 ≤ (S + 6) * Y := by nlinarith
  have e2 : a * (a * (S + 2 * Y + 1) + 1 + 1) + 1 ≤ a ^ 2 * (S + 2 * Y + 4) := by nlinarith
  have e3Impl : a ^ 2 * (S + 2 * Y + 4) ≤ a ^ 2 * ((S + 6) * Y) := Nat.mul_le_mul_left _ e1
  have e4 : a ^ 2 * ((S + 6) * Y) ≤ X * Y := by
    rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hX
  omega

private lemma bBound_48 (hG : ValuationCondition G) (b : ℕ) : b ≤ G b := by
  have h1 : b + 2 ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  have := hG.2 b
  omega

private lemma monotoneGtPow_7 (hG : ValuationCondition G) (b : ℕ) : Monotone fun i => G^[i] b :=
  monotone_nat_of_le_succ fun i => by
    simp only [Function.iterate_succ_apply']
    exact bBound_48 hG _

private lemma xLePow_48 (hG : ValuationCondition G) {x i j b : ℕ} (hx : x ≤ G^[i] b) (hij : i ≤ j) :
    x ≤ G^[j] b :=
  hx.trans (monotoneGtPow_7 hG b hij)

private lemma powBoundInProof_907 (hG : ValuationCondition G) {x y B : ℕ} (hx : x ≤ B) (hy : y ≤ B) :
    x ^ y ≤ G B :=
  calc x ^ y ≤ (B + 2) ^ y := Nat.pow_le_pow_left (by omega) _
    _ ≤ (B + 2) ^ (B + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G B := hG.2 B

private lemma mulBoundInProof_335 (hG : ValuationCondition G) {x y B : ℕ} (hx : x ≤ B) (hy : y ≤ B) :
    x * y ≤ G B :=
  calc x * y ≤ (B + 2) ^ 2 := by nlinarith
    _ ≤ (B + 2) ^ (B + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G B := hG.2 B

private lemma addBound_487 (hG : ValuationCondition G) {x y B : ℕ} (hx : x ≤ B) (hy : y ≤ B) :
    x + y ≤ G B :=
  calc x + y ≤ (B + 2) ^ 2 := by nlinarith
    _ ≤ (B + 2) ^ (B + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G B := hG.2 B

private lemma addLePow_249 (hG : ValuationCondition G) {x y i b : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']; exact addBound_487 hG hx hy

private lemma mulLePow_106 (hG : ValuationCondition G) {x y i b : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x * y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']; exact mulBoundInProof_335 hG hx hy

private lemma powBoundInProof_1856 (hG : ValuationCondition G) {x y i b : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x ^ y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']; exact powBoundInProof_907 hG hx hy

private lemma factorialLePow_34 (hG : ValuationCondition G) {x i b : ℕ} (hx : x ≤ G^[i] b) :
    x.factorial ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact (Nat.factorial_le_pow x).trans (powBoundInProof_907 hG hx hx)

private lemma cLePow_14 (hG : ValuationCondition G) {c : ℕ} (hc : c ≤ 4) (i b : ℕ) :
    c ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  have h : 2 ^ 2 ≤ (G^[i] b + 2) ^ (G^[i] b + 2) :=
    (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have := hG.2 (G^[i] b)
  omega

private lemma factorialLePow_31 (hG : ValuationCondition G) (g D : ℕ) :
    factorialInProof_182 g D * (G (g + 2 * D) + (2 * D).factorial + 1) ≤ G^[99] (g + D) := by
  set b := g + D
  have hg : g ≤ G^[0] b := by simp only [Function.iterate_zero, id]; omega
  have hD : D ≤ G^[0] b := by simp only [Function.iterate_zero, id]; omega
  have h1 : 1 ≤ G^[1] b := cLePow_14 hG (by norm_num) 0 b
  have h2 : 2 ≤ G^[1] b := cLePow_14 hG (by norm_num) 0 b
  have h3 : 3 ≤ G^[1] b := cLePow_14 hG (by norm_num) 0 b
  have h4 : 4 ≤ G^[1] b := cLePow_14 hG (by norm_num) 0 b
  have h5 : 5 ≤ G^[2] b := by simpa using addLePow_249 hG h4 h1
  have h6Impl : 6 ≤ G^[2] b := by simpa using addLePow_249 hG h3 h3
  have hg1 : g + 1 ≤ G^[2] b := addLePow_249 hG (xLePow_48 hG hg (by norm_num)) h1
  have hg3 : g + 3 ≤ G^[2] b := addLePow_249 hG (xLePow_48 hG hg (by norm_num)) h3
  have hPowIdentity_603 : g * (g + 3) ≤ G^[3] b := mulLePow_106 hG (xLePow_48 hG hg (by norm_num)) hg3
  have hA : g * (g + 3) + 3 ≤ G^[4] b := addLePow_249 hG hPowIdentity_603 (xLePow_48 hG h3 (by norm_num))
  have hf : g.factorial ≤ G^[1] b := factorialLePow_34 hG hg
  have hB : g.factorial * (g * (g + 3) + 3) ≤ G^[5] b :=
      mulLePow_106 hG (xLePow_48 hG hf (by norm_num)) hA
  have hC : g.factorial * (g * (g + 3) + 3) + 1 ≤ G^[6] b :=
    addLePow_249 hG hB (xLePow_48 hG h1 (by norm_num))
  have hInv : factorialInProof_167 g ≤ G^[7] b := mulLePow_106 hG (xLePow_48 hG h3 (by norm_num)) hC
  have hFactorialIdentity_20 : factorialInProof_167 g + 6 ≤ G^[8] b := addLePow_249 hG hInv (xLePow_48 hG h6Impl (by norm_num))
  have hsq : (g + 1) ^ 2 ≤ G^[3] b := powBoundInProof_1856 hG hg1 (xLePow_48 hG h2 (by norm_num))
  have modMonomialInProof : mvPolynomialInProof_82 g ≤ G^[9] b := mulLePow_106 hG (xLePow_48 hG hsq (by norm_num)) hFactorialIdentity_20
  have stdAddCharInProof_11 : g + 5 ≤ G^[3] b := addLePow_249 hG (xLePow_48 hG hg (by norm_num)) h5
  have hPowIdentity_770 : g * (g + 5) ≤ G^[4] b := mulLePow_106 hG (xLePow_48 hG hg (by norm_num)) stdAddCharInProof_11
  have hNCImpl : corollariesCurves_27 g ≤ G^[5] b := addLePow_249 hG hPowIdentity_770 (xLePow_48 hG h4 (by norm_num))
  have clsInProof_10 : mvPolynomialInProof_82 g * corollariesCurves_27 g ≤ G^[10] b :=
      mulLePow_106 hG modMonomialInProof (xLePow_48 hG hNCImpl (by norm_num))
  have h2D : 2 * D ≤ G^[1] b := by rw [two_mul]; exact addLePow_249 hG hD hD
  have hPowEqPowBound_51 : 4 ^ (2 * D) ≤ G^[2] b := powBoundInProof_1856 hG h4 h2D
  have hX : (mvPolynomialInProof_82 g * corollariesCurves_27 g) ^ (4 ^ (2 * D)) ≤ G^[11] b :=
    powBoundInProof_1856 hG clsInProof_10 (xLePow_48 hG hPowEqPowBound_51 (by norm_num))
  have hfDImpl : (2 * D).factorial ≤ G^[2] b := factorialLePow_34 hG h2D
  have hFactorialIdentity_28 : (2 * D).factorial + 1 ≤ G^[3] b := addLePow_249 hG hfDImpl (xLePow_48 hG h1 (by norm_num))
  have h2f : 2 * ((2 * D).factorial + 1) ≤ G^[4] b :=
      mulLePow_106 hG (xLePow_48 hG h2 (by norm_num)) hFactorialIdentity_28
  have hE : factorialMvPolynomial_5 g D ≤ G^[12] b := addLePow_249 hG (xLePow_48 hG h2f (by norm_num)) hX
  have hS : (g + 1) ^ (2 * D) ≤ G^[3] b := powBoundInProof_1856 hG hg1 (xLePow_48 hG h2D (by norm_num))
  have hS1 : (g + 1) ^ (2 * D) + 1 ≤ G^[4] b := addLePow_249 hG hS (xLePow_48 hG h1 (by norm_num))
  have hMap_3 : factorialMvPolynomial_5 g D + 3 ≤ G^[13] b := addLePow_249 hG hE (xLePow_48 hG h3 (by norm_num))
  have hM : ((g + 1) ^ (2 * D) + 1) * (factorialMvPolynomial_5 g D + 3) ≤ G^[14] b :=
    mulLePow_106 hG (xLePow_48 hG hS1 (by norm_num)) hMap_3
  have algebraMapInProof_159 : (((g + 1) ^ (2 * D) + 1) * (factorialMvPolynomial_5 g D + 3)) ^ D ≤ G^[15] b :=
    powBoundInProof_1856 hG hM (xLePow_48 hG hD (by norm_num))
  have hMBound_9 : 2 * (((g + 1) ^ (2 * D) + 1) * (factorialMvPolynomial_5 g D + 3)) ^ D ≤ G^[16] b :=
    mulLePow_106 hG (xLePow_48 hG h2 (by norm_num)) algebraMapInProof_159
  have hPowIdentity_805 : 2 * (((g + 1) ^ (2 * D) + 1) * (factorialMvPolynomial_5 g D + 3)) ^ D + 1 ≤ G^[17] b :=
    addLePow_249 hG hMBound_9 (xLePow_48 hG h1 (by norm_num))
  have hDf : D.factorial ≤ G^[1] b := factorialLePow_34 hG hD
  have hH : D.factorial * (2 * (((g + 1) ^ (2 * D) + 1) * (factorialMvPolynomial_5 g D + 3)) ^ D + 1) ≤
      G^[18] b := mulLePow_106 hG (xLePow_48 hG hDf (by norm_num)) hPowIdentity_805
  have scaleInProof_6 : factorialInProof_182 g D ≤ G^[19] b := addLePow_249 hG hH (xLePow_48 hG h1 (by norm_num))
  have hDiscrEqOne : g + 2 * D ≤ G^[2] b := addLePow_249 hG (xLePow_48 hG hg (by norm_num)) h2D
  have hFInProof : G (g + 2 * D) ≤ G^[3] b := by
    rw [Function.iterate_succ_apply']; exact hG.1 hDiscrEqOne
  have coefficientNormInProof : G (g + 2 * D) + (2 * D).factorial ≤ G^[4] b :=
    addLePow_249 hG hFInProof (xLePow_48 hG hfDImpl (by norm_num))
  have hT : G (g + 2 * D) + (2 * D).factorial + 1 ≤ G^[5] b :=
    addLePow_249 hG coefficientNormInProof (xLePow_48 hG h1 (by norm_num))
  exact xLePow_48 hG (mulLePow_106 hG scaleInProof_6 (xLePow_48 hG hT (by norm_num))) (by norm_num)

end PairFilterLogUpdateCommData

section Main
variable {F L : Type} [Field F] [Field L]

private lemma detEqMatrix (z : PointImpl L F) {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι L)
    (h : ∀ i j, A i j ∈ z.A) : z.val A.det = (A.map z.val).det := by
  let A' : Matrix ι ι z.A := fun i j => ⟨A i j, h i j⟩
  have hA : A = A'.map z.A.subtype := by ext i j; rfl
  have hdetImpl : A.det = z.A.subtype A'.det := by rw [hA, RingHom.map_det]; rfl
  rw [hdetImpl]
  change z.val ((A'.det : z.A) : L) = _
  rw [pointEq (A'.det).2, Subtype.coe_eta, RingHom.map_det]
  congr 1
  ext i j
  change z.φ (A' i j) = z.val (A i j)
  rw [pointEq (h i j)]



end Main

public theorem liftCondition_117 : LiftCondition_88 := by
  intro _ G G' hL _ hT F K _ _ _ _ 𝓑 P₀ y g H q P z hS hq hN hE e he D β
  classical
  have hG : ValuationCondition G := hL.1
  have hcard : Fintype.card 𝓑.CardCarrier ≤ g := hS.card_le
  have hH : 0 ≤ H := (valueNonneg_18 _).trans (hS.table 0 0 0 0)
  have hDualEqBy : ∀ j l r, 𝓑.D^[r] (𝓑.dual l) ∈ (q j).1 := by
    intro j l r
    induction r with
    | zero => exact ((hq j).2.2 _ (Or.inr (Or.inr (Or.inr ⟨l, rfl⟩)))).1
    | succ r ih =>
      rw [Function.iterate_succ_apply']
      exact (hq j).1 _ ih
  have hOMembership_3 : ∀ j, 𝓑.t ∈ (q j).1 := fun j => ((hq j).2.2 _ (Or.inl rfl)).1
  have hSMemO : ∀ j b, 𝓑.s b ∈ (q j).1 := fun j b => by
    unfold MatrixIsSymmHermiteHermiteData.s
    exact mul_mem (pow_mem (hOMembership_3 j) _) (hDualEqBy j b.1 0)
  have hmem : ∀ j f, f ∈ (q j).1 →
      P.x (.inl j) f ∈ z.A ∧ z.val (P.x (.inl j) f) = valueImpl (q j) f :=
    fun j f hf => hE.mem (.inl j) f hf
  let gen : ℕ → Set P.L := fun k => {a | ∃ j, a = P.x (.inl j) 𝓑.t} ∪
    {a | ∃ j l r, r ≤ k ∧ a = P.x (.inl j) (𝓑.D^[r] (𝓑.dual l))}
  let c : ℝ := G (g + 2 * D) * (1 + H) + (2 * D).factorial + 1
  have hG1Impl : ∀ b, 1 ≤ G b := fun b => le_trans (Nat.one_le_pow _ _ (by omega)) (hG.2 b)
  have hc : 1 ≤ c := by
    have : 0 ≤ (G (g + 2 * D) : ℝ) * (1 + H) := by positivity
    simp only [c]; linarith [(Nat.cast_nonneg (2 * D).factorial : (0 : ℝ) ≤ _)]
  have hgenericImage : ∀ k ≤ 2 * D, ∀ a ∈ gen k, a ∈ z.A ∧ ht (z.val a) ≤ c := by
    intro k hk a ha
    rcases ha with ⟨j, rfl⟩ | ⟨j, l, r, hr, rfl⟩
    · obtain ⟨h1, h2⟩ := hmem j _ (hOMembership_3 j)
      refine ⟨h1, ?_⟩
      rw [h2]
      have hvImpl := ((hq j).2.2 _ (Or.inl rfl)).2
      have : H ≤ G (g + 2 * D) * (1 + H) := by
        have : (1 : ℝ) ≤ G (g + 2 * D) := by exact_mod_cast hG1Impl _
        nlinarith
      simp only [c]; linarith [(Nat.cast_nonneg (2 * D).factorial : (0 : ℝ) ≤ _)]
    · obtain ⟨h1, h2⟩ := hmem j _ (hDualEqBy j l r)
      refine ⟨h1, ?_⟩
      rw [h2]
      set v := valueImpl (q j) (𝓑.D^[r] (𝓑.dual l))
      have hT' := hT F K 𝓑 P₀ y g H (q j) hS (hq j) l r
      have hfac : (r.factorial : F) ≠ 0 := by exact_mod_cast r.factorial_ne_zero
      have hvImpl : v = v / r.factorial * r.factorial := by field_simp
      have h3 : ht v ≤ G (g + r) * (1 + H) + r.factorial := by
        rw [hvImpl]
        exact (mulLeAdd_5 _ _).trans (add_le_add hT' (logBound_10 _))
      have monicInProof_33 : (G (g + r) : ℝ) ≤ G (g + 2 * D) := by
        exact_mod_cast hG.1 (by omega)
      have hfm : (r.factorial : ℝ) ≤ (2 * D).factorial := by
        exact_mod_cast Nat.factorial_le (by omega)
      have : (G (g + r) : ℝ) * (1 + H) ≤ G (g + 2 * D) * (1 + H) :=
        mul_le_mul_of_nonneg_right monicInProof_33 (by linarith)
      simp only [c]; linarith
  have hd : ∀ j' k, ∀ a ∈ gen k, LamInsertRangeParData z gen (k + 1) 2 (P.pd (.inl j') a) := by
    intro j' k a ha
    rcases ha with ⟨j, rfl⟩ | ⟨j, l, r, hr, rfl⟩
    · rw [P.hEqInProof]
      split_ifs
      · rw [𝓑.hOneIdentity, map_one]; exact genInProof_9 le_rfl
      · exact genInProof_11 (by omega)
    · rw [P.hEqInProof]
      split_ifs with hj
      · have : P.x (.inl j') (𝓑.D (𝓑.D^[r] (𝓑.dual l))) ∈ gen (k + 1) := by
          refine Or.inr ⟨j', l, r + 1, by omega, ?_⟩
          rw [Function.iterate_succ_apply']
        exact (LamInsertRangeParData.gen this).mono le_rfl (by omega)
      · exact genInProof_11 (by omega)
  let M : Matrix 𝓑.CardCarrier 𝓑.CardCarrier P.L := Matrix.of fun j b => inlIdentity P (.inl j) b
  have hMatrixDistinct : ∀ j b, M j b = P.x (.inl j) 𝓑.t ^ (b.2 : ℕ) * P.x (.inl j) (𝓑.dual b.1) := by
    intro j b
    simp [M, inlIdentity, MatrixIsSymmHermiteHermiteData.s, map_mul, map_pow]
  have hGenIdentity_5 : ∀ j, LamInsertRangeParData z gen 0 1 (P.x (.inl j) 𝓑.t) :=
    fun j => LamInsertRangeParData.gen (Or.inl ⟨j, rfl⟩)
  have hGenIdentity_10 : ∀ j l, LamInsertRangeParData z gen 0 1 (P.x (.inl j) (𝓑.dual l)) :=
    fun j l => LamInsertRangeParData.gen (Or.inr ⟨j, l, 0, le_rfl, rfl⟩)
  have hb2 : ∀ b : 𝓑.CardCarrier, (b.2 : ℕ) ≤ g := fun b => by
    have := b.2.2
    have := hS.cardBound_5 b.1
    omega
  have extInProof_2 : ∀ j b, LamInsertRangeParData z gen 0 (g + 3) (M j b) := by
    intro j b
    rw [hMatrixDistinct]
    exact (LamInsertRangeParData.mul (genInProof_14 (hGenIdentity_5 j) (hb2 b)) (hGenIdentity_10 j b.1)).mono le_rfl (by omega)
  have hGenEqHcard : LamInsertRangeParData z gen 0 (g.factorial * (g * (g + 3) + 3) + 1) M.det := genFactorial_2 M extInProof_2 hcard
  have hCoeffEqMulPos : ∀ j b, M j b ∈ z.A := fun j b => (hmem j _ (hSMemO j b)).1
  have hDetDistinct_3 : z.val M.det ≠ 0 := by
    rw [detEqMatrix z M hCoeffEqMulPos]
    have : M.map z.val = Matrix.of fun j b => valueImpl (q j) (𝓑.s b) := by
      ext j b
      exact (hmem j _ (hSMemO j b)).2
    rw [this]
    exact hN.2.2
  have hGenEqBy_2 : ∀ a j, LamInsertRangeParData z gen 0 (g.factorial * (g * (g + 3) + 3) + 1) (M.adjugate a j) := by
    intro a j
    rw [Matrix.adjugate_apply]
    refine genFactorial_2 _ (fun i b => ?_) hcard
    rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs
      · exact genInProof_9 (by omega)
      · exact genInProof_11 (by omega)
    · exact extInProof_2 i b
  have hSubsetAdjoinIdentity_5 : ∀ a j, LamInsertRangeParData z gen 0 (factorialInProof_167 g) (M⁻¹ a j) := by
    intro a j
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    exact (LamInsertRangeParData.mul (LamInsertRangeParData.inv hGenEqHcard hDetDistinct_3) (hGenEqBy_2 a j)).mono le_rfl
      (le_of_eq (by unfold factorialInProof_167; ring))
  have hinv1 : 1 ≤ factorialInProof_167 g := by unfold factorialInProof_167; omega
  have hAevalIffMembership : ∀ a k n x, LamInsertRangeParData z gen k n x →
      LamInsertRangeParData z gen (k + 1) ((g + 1) * (factorialInProof_167 g + 2 * n ^ 3 + 1) + 1) (aevalIff_8 P a x) := by
    intro a k n x hx
    have happ : aevalIff_8 P a x = ∑ j, M⁻¹ a j * P.pd (.inl j) x := by
      simp [aevalIff_8, M]
    rw [happ]
    refine genMembership_6 _ _ (fun j _ => ?_) (by rw [Finset.card_univ]; omega)
    exact LamInsertRangeParData.mul ((hSubsetAdjoinIdentity_5 a j).mono (by omega) le_rfl) (LamInsertRangeParData.tendstoBound (P.pd (.inl j)) (hd j) hx)
  have hstepImpl : ∀ k n s (p : MvPolynomial 𝓑.CardCarrier P.L), SupportGenCondition z gen k n s p →
      SupportGenCondition z gen (k + 1) ((g + 1) * ((g + 1) * (factorialInProof_167 g + 2 * n ^ 3 + 1) + 1 + 1) + 1)
        ((g + 1) * s) (mvPolynomialCardCarrier_2 P p) := by
    intro k n s p hp
    unfold mvPolynomialCardCarrier_2
    refine genMembership_8 _ _ (fun a _ => ?_) (by rw [Finset.card_univ]; omega)
    exact (hp.genMemSupport (aevalIff_8 P a) (map_zero _) (fun x hx => hAevalIffMembership a k n x hx)).genMvPolynomial a
  let f := formallyUnramifiedIdeal P e / formallyUnramifiedIdeal P 0
  have hxv : ∀ j, z.val (P.x (.inl j) 𝓑.t) ≠ 0 := fun j => by
    rw [(hmem j _ (hOMembership_3 j)).2]
    have := hN.2.1 j 0 (Nat.zero_le _)
    simpa using this
  have hfB : LamInsertRangeParData z gen 0 (corollariesCurves_27 g) f := by
    have h1 : formallyUnramifiedIdeal P e = ∏ j, ((e : P.L) + -P.x (.inl j) 𝓑.t) := by
      simp [formallyUnramifiedIdeal, sub_eq_add_neg]
    have h2 : (formallyUnramifiedIdeal P 0)⁻¹ = ∏ j, -(P.x (.inl j) 𝓑.t)⁻¹ := by
      rw [formallyUnramifiedIdeal]
      simp only [Nat.cast_zero, zero_sub, ← Finset.prod_inv_distrib, inv_neg]
    have hA := genMembership_5 (N := g) Finset.univ _ (fun j _ =>
      (LamInsertRangeParData.add (LamInsertRangeParData.nat 0 e) (LamInsertRangeParData.neg (hGenIdentity_5 j))).mono le_rfl
        (show e + 1 + 1 + 1 ≤ g + 3 by omega)) (by rw [Finset.card_univ]; exact hcard)
    have hB := genMembership_5 (N := g) Finset.univ _ (fun j _ =>
      LamInsertRangeParData.neg (LamInsertRangeParData.inv (hGenIdentity_5 j) (hxv j))) (by rw [Finset.card_univ]; exact hcard)
    have := LamInsertRangeParData.mul hA hB
    change LamInsertRangeParData z gen 0 (corollariesCurves_27 g) (formallyUnramifiedIdeal P e / formallyUnramifiedIdeal P 0)
    rw [div_eq_mul_inv, h1, h2]
    exact this.mono le_rfl (le_of_eq (by unfold corollariesCurves_27; ring))
  have hΛ : 0 < mvPolynomialInProof_82 g * corollariesCurves_27 g := by unfold mvPolynomialInProof_82 corollariesCurves_27; positivity
  have realInProof_47 : mvPolynomialInProof_82 g ≤ mvPolynomialInProof_82 g * corollariesCurves_27 g :=
    Nat.le_mul_of_pos_right _ (by unfold corollariesCurves_27; omega)
  have hTm : ∀ m, SupportGenCondition z gen m ((mvPolynomialInProof_82 g * corollariesCurves_27 g) ^ (4 ^ m)) ((g + 1) ^ m)
      ((mvPolynomialCardCarrier_2 P)^[m] (MvPolynomial.C f)) := by
    intro m
    induction m with
    | zero =>
      change SupportGenCondition z gen 0 ((mvPolynomialInProof_82 g * corollariesCurves_27 g) ^ (4 ^ 0)) ((g + 1) ^ 0)
        (MvPolynomial.C f)
      rw [pow_zero, pow_one, pow_zero]
      exact (genMvPolynomial_2 hfB).mono le_rfl
        (Nat.le_mul_of_pos_left _ (by unfold mvPolynomialInProof_82; positivity)) le_rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      have hX : mvPolynomialInProof_82 g ≤ (mvPolynomialInProof_82 g * corollariesCurves_27 g) ^ (4 ^ m) :=
        realInProof_47.trans (Nat.le_self_pow (by positivity) _)
      have hX1 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero (4 ^ m) hΛ.ne')
      refine (hstepImpl _ _ _ _ ih).mono le_rfl ((coeffLeCard g _ hX hX1).trans
        (le_of_eq (by rw [← pow_mul, ← pow_succ]))) (le_of_eq (by ring))
  have hFactorialDistinct : ∀ m : ℕ, z.val ((m.factorial : ℕ) : P.L) ≠ 0 := by
    intro m
    have h := hE.const (m.factorial : F)
    rw [map_natCast] at h
    rw [h.2]
    exact_mod_cast m.factorial_ne_zero
  have hNormLeX : ∀ m ≤ 2 * D, SupportGenCondition z gen (2 * D) (factorialMvPolynomial_5 g D) ((g + 1) ^ (2 * D))
      (coeffImpl P f m) := by
    intro m hm
    unfold coeffImpl
    have := SupportGenCondition.smul (LamInsertRangeParData.inv (LamInsertRangeParData.nat m m.factorial) (hFactorialDistinct m)) (hTm m)
    refine this.mono hm ?_ (Nat.pow_le_pow_right (by omega) hm)
    unfold factorialMvPolynomial_5
    have h1 : m.factorial ≤ (2 * D).factorial := Nat.factorial_le hm
    have h2 : (mvPolynomialInProof_82 g * corollariesCurves_27 g) ^ (4 ^ m) ≤
        (mvPolynomialInProof_82 g * corollariesCurves_27 g) ^ (4 ^ (2 * D)) :=
      Nat.pow_le_pow_right hΛ (Nat.pow_le_pow_right (by omega) hm)
    omega
  have independentInProof_2 : SupportGenCondition z gen (2 * D) (factorialInProof_182 g D)
      (D.factorial * ((g + 1) ^ (2 * D) + 1) ^ D) (mvPolynomialCardCarrier P e D) := by
    unfold mvPolynomialCardCarrier matrixDet_7
    refine genFactorial _ (fun i j => hNormLeX _ ?_) (by unfold factorialMvPolynomial_5; omega) (by simp)
    have := i.isLt
    have := j.isLt
    omega
  rw [coeffIdentity_161]
  have hc0 := (independentInProof_2.2 β).heightImpl hgenericImage hE.inv hc le_rfl
  refine hc0.2.trans ?_
  have hcast : ((factorialInProof_182 g D : ℕ) : ℝ) * (G (g + 2 * D) + (2 * D).factorial + 1) ≤
      G' (g + D) := by
    exact_mod_cast (factorialLePow_31 hG g D).trans (hL.2 _)
  have rEqZero : (0 : ℝ) ≤ (2 * D).factorial := Nat.cast_nonneg _
  calc (factorialInProof_182 g D : ℝ) * c
      ≤ (factorialInProof_182 g D : ℝ) * ((G (g + 2 * D) + (2 * D).factorial + 1) * (1 + H)) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        simp only [c]
        nlinarith
    _ ≤ G' (g + D) * (1 + H) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hcast (by linarith)

end Corollaries.Curves
