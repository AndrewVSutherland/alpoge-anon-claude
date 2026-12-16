module
public import P.VarietiesOverNumberFields.SpecialisationAtPlaces.LogBound
public import P.BombieriLangHeights.DivisorialModels.Shift
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section
namespace Arithmetic.CompleteVarieties
open AbcStatement NumberField Height Module Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.V.EffectiveLogDerivatives.HeightTransferImpl Arithmetic.V.SchemeSetting Variety
open LiftLangCondition_3


section Value
variable {K F : Type} [Field K] [Field F] (z : PointImpl K F)

private theorem pointEq {a : K} (ha : a ∈ z.A) : z.val a = z.φ ⟨a, ha⟩ := by
  unfold PointImpl.val
  simp only [ha, ↓reduceDIte]

private theorem valueEqZero_2 : z.val 0 = 0 := by
  rw [pointEq z z.A.zero_mem]
  exact map_zero z.φ

private theorem addNePadicValRat {a c : K} (ha : a ∈ z.A) (hc : c ∈ z.A) : z.val (a + c) = z.val a + z.val c := by
  rw [pointEq z ha, pointEq z hc, pointEq z (z.A.add_mem ha hc)]
  exact map_add z.φ ⟨a, ha⟩ ⟨c, hc⟩

private theorem algebraMapInProof_2 {a c : K} (ha : a ∈ z.A) (hc : c ∈ z.A) : z.val (a * c) = z.val a * z.val c := by
  rw [pointEq z ha, pointEq z hc, pointEq z (z.A.mul_mem ha hc)]
  exact map_mul z.φ ⟨a, ha⟩ ⟨c, hc⟩

private theorem valuationEqOne : z.val 1 = 1 := by
  rw [pointEq z z.A.one_mem]
  exact map_one z.φ

private theorem prodIdentity_4 {ι : Type} [Fintype ι] (f : ι → K) (hf : ∀ i, f i ∈ z.A) :
    z.val (∏ i, f i) = ∏ i, z.val (f i) := by
  have h1 : ((∏ i, (⟨f i, hf i⟩ : z.A) : z.A) : K) = ∏ i, f i := by simp
  rw [← h1, pointEq z (SetLike.coe_mem _), Subtype.coe_eta, map_prod]
  exact Finset.prod_congr rfl fun i _ => (pointEq z (hf i)).symm

end Value

section Norms
variable (hL : NumberFieldPlaceCondition) {F : Type} [Field F] [NumberField F] (w : Place F)
include hL

private theorem normIdentity_25 {ι : Type} [Fintype ι] (f : ι → F) : w.norm (∏ i, f i) = ∏ i, w.norm (f i) := by
  have h0 : w.norm 1 ≠ 0 := fun h => one_ne_zero ((((hL F).1 w 1 1).2.2.2.1).1 h)
  have h1 : w.norm 1 = 1 := by
    have h := ((hL F).1 w 1 1).1
    rw [one_mul] at h
    exact mul_left_cancel₀ h0 (h.symm.trans (mul_one _).symm)
  let φ : F →* ℝ := { toFun := w.norm, map_one' := h1, map_mul' := fun x y => ((hL F).1 w x y).1 }
  exact map_prod φ f Finset.univ

private theorem boundBound {N N' : ℕ+} (h : (N : ℕ) ∣ N') : w.bound N ≤ w.bound N' := by
  obtain ⟨m, hm⟩ := h
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hm
  have he : N' = N * ⟨m, hm0⟩ := PNat.eq hm
  rw [he, ((hL F).2.1 w N ⟨m, hm0⟩).2.1]
  exact le_mul_of_one_le_right (zero_le_one.trans ((hL F).2.1 w N 1).1) ((hL F).2.1 w ⟨m, hm0⟩ 1).1

end Norms

private theorem factorialDivisibility_4 (g k : ℕ) : g.factorial ^ k ∣ (k * g).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (mul_dvd_mul_right ih _).trans (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

private theorem matrixDetIdentity_9 (P : Pair) (u : Fin P.n → P.K) (hu : ∀ i, u i ≠ 0) :
    P.matrixDet u * ∏ i, u i = arithmeticEqMvPolynomial P.aevalEqPolynomial u := by
  have h : (Matrix.of fun i j => P.aevalEqPolynomial j (u i)) = Matrix.of fun i j => u i * (P.aevalEqPolynomial j (u i) / u i) := by
    ext i j
    simp [mul_div_cancel₀ _ (hu i)]
  have h' := Matrix.det_mul_column u (Matrix.of fun i j => P.aevalEqPolynomial j (u i) / u i)
  simp only [Matrix.of_apply] at h'
  rw [arithmeticEqMvPolynomial, h, h', Pair.matrixDet, mul_comm]

theorem sqrtBoundIndep : LiftLangCondition_3 := by
  intro hL G G' hG hS hT g P T s t b hP hD hs ht hb hO F _ _ z w hz hbdImpl
  obtain ⟨hFtImpl, modelInProof_49, hsum, hbs, htsImpl, hsh⟩ := sqrtBound hG hS hP hD hs ht hb
  set g₁ := G^[3] g
  have hLeTransIdentity_15 : g ≤ g₁ := hG.1.bLePow 3 g
  have hPowEqIterateSuccApply : G g₁ ≤ G' g := by omega
  have hgen : AlgOfSizeCondition (G g₁) (indepInProof_4 P T hP.2.1).y z := fun f hf =>
    hz f ((show AlgOfSize (G g₁) (P.x ∘ T) f from hf).elim fun H hH =>
      ⟨H, hH.1, ⟨hH.2.1.1.trans hPowEqIterateSuccApply, hH.2.1.2.trans (Nat.pow_le_pow_right (by norm_num) hPowEqIterateSuccApply)⟩, hH.2.2⟩)
  have hDNeTop : ∀ j, w.norm (z.val (t j)) ≤ w.bound (factorial g₁) := fun j =>
    (hbdImpl j).trans (boundBound hL w (by simpa [factorial] using Nat.factorial_dvd_factorial hLeTransIdentity_15))
  obtain ⟨I, hI⟩ := hT (indepInProof_4 P T hP.2.1) g₁ (Fin s) (Fin P.n → Fin s) t _ hFtImpl modelInProof_49 hO F z w hgen hDNeTop
  set J := arithmeticEqMvPolynomial P.aevalEqPolynomial (t ∘ I) with hJImpl
  set y : Fin P.n → F := fun i => z.val (t (I i))
  have hl1Impl := (hL F).1 w
  have hl2Impl := (hL F).2.1 w
  have hMem_21 : b ∈ z.A := hz b hbs
  have htA : ∀ j, t j ∈ z.A := fun j => hz _ (htsImpl j)
  have hJA : J ∈ z.A := hz _ (hsh I ∅).2.1
  have hbJImpl : 1 ≤ w.bound (factorial (G g₁)) * w.norm (z.val b * z.val J) := by
    rw [← algebraMapInProof_2 z hMem_21 hJA]
    exact hI
  have hMulDistinct_10 : z.val b * z.val J ≠ 0 := fun h0 => by
    rw [h0, ((hl1Impl 0 0).2.2.2.1).2 rfl, mul_zero] at hbJImpl
    exact absurd hbJImpl (by norm_num)
  have hzJ : z.val J ≠ 0 := right_ne_zero_of_mul hMulDistinct_10
  have hJ0Impl : J ≠ 0 := fun h0 => hzJ (by rw [h0, valueEqZero_2])
  have ht0Impl : ∀ i, t (I i) ≠ 0 := fun i h0 => hJ0Impl (Matrix.det_eq_zero_of_row_eq_zero i fun j => by simp [h0])
  have hLogLeAdd_3 : P.matrixDet (t ∘ I) ∈ z.A := by
    have h := (hsh I ∅).2.2
    have he : shift t I ∅ = t ∘ I := funext fun i => by simp [shift]
    rw [he] at h
    exact hz _ h
  have hy0 : ∀ i, y i ≠ 0 := by
    have hprodImpl : z.val J = z.val (P.matrixDet (t ∘ I)) * ∏ i, y i := by
      have hCoeffMemComap : (∏ i, (t ∘ I) i) ∈ z.A := z.A.prod_mem fun i _ => htA (I i)
      rw [hJImpl, ← matrixDetIdentity_9 P (t ∘ I) ht0Impl, algebraMapInProof_2 z hLogLeAdd_3 hCoeffMemComap,
        prodIdentity_4 z (t ∘ I) fun i => htA _]
      rfl
    have h := hzJ
    rw [hprodImpl] at h
    exact fun i => Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul h) i (Finset.mem_univ i)
  obtain ⟨S, hS1, hS2⟩ := logBound_8 hL w y (z.val J) (z.val b) (factorial g) (factorial (G g₁))
    (fun i => hbdImpl (I i)) hy0 hbJImpl
  set u := shift t I S with hu
  have hMem_23 : ∀ i, u i ∈ z.A := fun i => hz _ ((hsh I S).1 i)
  have hvalImpl : ∀ i, z.val (u i) = if i ∈ S then 1 + y i else y i := by
    intro i
    simp only [hu, shift]
    split_ifs
    · rw [addNePadicValRat z z.A.one_mem (htA _), valuationEqOne]
    · rfl
  have hu0 : ∀ i, u i ≠ 0 := by
    intro i h0
    have h := hvalImpl i
    rw [h0, valueEqZero_2] at h
    split_ifs at h with hi
    · exact hS1 i hi h.symm
    · exact hy0 i h.symm
  have hjacImpl : arithmeticEqMvPolynomial P.aevalEqPolynomial u = J := by
    rw [hJImpl, arithmeticEqMvPolynomial, arithmeticEqMvPolynomial]
    congr 1
    ext i j
    simp only [Matrix.of_apply, hu, shift, Function.comp_apply]
    split_ifs <;> simp
  have hkeyImpl : P.matrixDet u * ∏ i, u i = J := (matrixDetIdentity_9 P u hu0).trans hjacImpl
  have hLogNonneg : P.matrixDet u ≠ 0 := fun h0 => hJ0Impl (by rw [← hkeyImpl, h0, zero_mul])
  have hLogEqBy_149 : P.matrixDet u ∈ z.A := hz _ (hsh I S).2.2
  have hzu : ∏ i, z.val (u i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => by
    rw [hvalImpl i]
    split_ifs with hi
    · exact hS1 i hi
    · exact hy0 i
  have hMatrixDetEqProd : z.val (P.matrixDet u) = z.val J / ∏ i, z.val (u i) := by
    rw [eq_div_iff hzu, ← prodIdentity_4 z _ hMem_23, ← algebraMapInProof_2 z hLogEqBy_149 (z.A.prod_mem fun i _ => hMem_23 i), hkeyImpl]
  have hnorm : w.norm (z.val (P.matrixDet u)) =
      w.norm (z.val J) / ∏ i, w.norm (if i ∈ S then 1 + y i else y i) := by
    rw [hMatrixDetEqProd, div_eq_mul_inv, (hl1Impl _ _).1, (hl1Impl _ 0).2.1, normIdentity_25 hL w, ← div_eq_mul_inv]
    simp only [hvalImpl]
  have hPlaceEqBy : normNormFinrank w (z.val ∘ u) = normNormFinrank w fun i => if i ∈ S then 1 + y i else y i := by
    congr 1
    exact funext hvalImpl
  have hdvd : ((factorial g ^ (P.n + 1) * factorial (G g₁) : ℕ+) : ℕ) ∣ (factorial (G' g) : ℕ) := by
    rw [PNat.mul_coe, PNat.pow_coe]
    simp only [factorial, PNat.mk_coe]
    refine (mul_dvd_mul_right (factorialDivisibility_4 g (P.n + 1)) _).trans
      ((Nat.factorial_mul_factorial_dvd_factorial_add _ _).trans (Nat.factorial_dvd_factorial ?_))
    linarith
  have hB : Real.log (w.bound (factorial g ^ (P.n + 1) * factorial (G g₁))) ≤
      Real.log (w.bound (factorial (G' g))) :=
    Real.log_le_log (zero_lt_one.trans_le (hl2Impl _ 1).1) (boundBound hL w hdvd)
  refine ⟨u, (hsh I S).1, hLogNonneg, ?_⟩
  rw [hnorm, hPlaceEqBy]
  linarith

end Arithmetic.CompleteVarieties
