module

public import P.WittLinearExtension.TeichmullerFibres.AddIdentity
public import P.WittLinearExtension.TeichmullerFibres.LamGamCondition
public import P.WittLinearExtension.TeichmullerFibres.DiagonalTransvection

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones.BlockTriangularOneDetOfUpperTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction Matrix ArtinLSeries.WittLinearExtension

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} {ξ : SubmoduleZModCarrier W (m + 1)} {Z : Fin (r + 1) → MixedSampleSpace → ZMod (p ^ (m + 1))}
  {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem rangeEqMax_7 {f : ℕ → ℝ≥0} (hf : Antitone f) (l : ℕ) : ∀ n : ℕ,
    ∑ j ∈ Finset.range n, (if l ≤ j then f j - f (j + 1) else 0) = f l - f (max l n)
  | 0 => by rw [Finset.sum_range_zero, max_eq_left (Nat.zero_le l), tsub_self]
  | n + 1 => by
    rw [Finset.sum_range_succ, rangeEqMax_7 hf l n]
    by_cases h : l ≤ n
    · rw [if_pos h, max_eq_right h, max_eq_right (by omega : l ≤ n + 1)]
      exact tsub_add_tsub_cancel (hf h) (hf (Nat.le_succ n))
    · rw [if_neg h, max_eq_left (by omega : n ≤ l), max_eq_left (by omega : n + 1 ≤ l), tsub_self, add_zero]

theorem subMembershipIdentity_12 (hc : AntitoneCondition (m + 1) c) (i : Fin (r + 1)) (l : ℕ) :
    ArithmeticProofFramework.Ultralimits.subMembership (fun j : Fin (m + 1) => evalEqZero_2 (m + 1) c (i, j)) l = c i l := by
  have h := rangeEqMax_7 (hc.1 i) l (m + 1)
  rw [hc.2 i (max l (m + 1)) (le_max_right l (m + 1)), tsub_zero] at h
  exact (Fin.sum_univ_eq_sum_range (fun j => if l ≤ j then c i j - c i (j + 1) else 0) (m + 1)).trans h

theorem gamPos (hUI : U ⊆ windowRange p) (ok : SubringLamCondition p (gam U) lam) : ∃ μ ∈ windowRange p, 0 < gam U μ := by
  by_contra hNeInProof
  push_neg at hNeInProof
  have h0 : gam U = 0 := by
    funext μ
    by_cases hμ : μ ∈ U
    · exact le_antisymm (hNeInProof μ (hUI hμ)) (by positivity)
    · simp [gam, hμ]
  have h := ok.pos
  rw [h0] at h
  simp [weightInner] at h

theorem subMembershipEqCell (hUI : U ⊆ windowRange p) (ok : SubringLamCondition p (gam U) lam) (hc : AntitoneCondition (m + 1) c) (hic : CastSuccSuccCondition p (gam_2 c U))
    (i : Fin r) (k : ℕ) :
    ArithmeticProofFramework.Ultralimits.subMembership (fun j : Fin (m + 1) => evalEqZero_2 (m + 1) c (i.castSucc, j)) (k + 1) ≤
      ArithmeticProofFramework.Ultralimits.subMembership (fun j : Fin (m + 1) => evalEqZero_2 (m + 1) c (i.succ, j)) k := by
  rw [subMembershipIdentity_12 hc, subMembershipIdentity_12 hc]
  obtain ⟨μ, hμ, hpos⟩ := gamPos hUI ok
  have h := hic.2 i k μ hμ
  simp only [gam_2, Pi.smul_apply, smul_eq_mul] at h
  exact le_of_mul_le_mul_right h hpos

def matrixInProof_786 (M : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittVectorSubfieldCarrier p)) : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittVectorSubfieldCarrier p) :=
  Matrix.of fun i l => (p : WittVectorSubfieldCarrier p) ^ ((l : ℕ) - i) * M i l

omit [NeZero p] in
theorem transvectionCastSucc (i : Fin r) (y : WittVectorSubfieldCarrier p) :
    (transvection i.castSucc i.succ y : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittVectorSubfieldCarrier p)).BlockTriangular id := by
  intro j l hlj
  have hjl : j ≠ l := (ne_of_lt hlj).symm
  simp only [transvection, Matrix.add_apply, Matrix.one_apply_ne hjl, Matrix.single_apply, zero_add]
  rw [if_neg]
  rintro ⟨rfl, rfl⟩
  exact absurd hlj (lt_asymm ((show i.castSucc < i.succ from Fin.castSucc_lt_succ)))

omit [NeZero p] in
theorem matrixEqTransvection_2 {M : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittVectorSubfieldCarrier p)} (hM : M.BlockTriangular id)
    (i : Fin r) (y : WittVectorSubfieldCarrier p) :
    matrixInProof_786 (transvection i.castSucc i.succ y * M) =
      transvection i.castSucc i.succ ((p : WittVectorSubfieldCarrier p) * y) * matrixInProof_786 M := by
  ext j l
  by_cases hj : j = i.castSucc
  · subst hj
    simp only [matrixInProof_786, Matrix.of_apply, transvection_mul_apply_same]
    by_cases hl : (i.succ : ℕ) ≤ l
    · have e : (l : ℕ) - (i.castSucc : ℕ) = ((l : ℕ) - (i.succ : ℕ)) + 1 := by
        simp only [Fin.coe_castSucc, Fin.val_succ] at hl ⊢
        omega
      rw [e, pow_succ]
      ring
    · rw [hM (show id l < id i.succ from (Fin.lt_def.2 (by omega) : l < i.succ))]
      ring
  · simp only [matrixInProof_786, Matrix.of_apply, transvection_mul_apply_of_ne, hj, ne_eq, not_false_eq_true]

omit [NeZero p] in
theorem matrixEqOne_133 : matrixInProof_786 (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittVectorSubfieldCarrier p)) = 1 := by
  ext i l
  by_cases h : i = l
  · subst h
    simp [matrixInProof_786]
  · simp [matrixInProof_786, Matrix.one_apply_ne h]

omit [NeZero p] in
theorem matrixIdentity_938 (y : WittVectorSubfieldCarrier p) : matrixInProof_786 (matrixInProof_53 r y) = matrixInProof_53 r ((p : WittVectorSubfieldCarrier p) * y) := by
  ext i l
  simp only [matrixInProof_786, matrixInProof_53, Matrix.of_apply]
  ring

omit [NeZero p] in
theorem transvectionEqUpdateRow (a b : Fin (r + 1)) (t : WittVectorSubfieldCarrier p) (M : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittVectorSubfieldCarrier p)) :
    transvection a b t * M = M.updateRow a (M a + t • M b) := by
  ext j l
  by_cases hj : j = a
  · subst hj
    simp [transvection_mul_apply_same, updateRow_self]
  · rw [transvection_mul_apply_of_ne (ha := hj), updateRow_ne hj]

omit [NeZero p] in
theorem matrixInProof_764 {M : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittVectorSubfieldCarrier p)} (hu : M.BlockTriangular id)
    (hd : ∀ j, M j j = 1) (x : WittVectorSubfieldCarrier p) : OrthonormalCondition (matrixInProof_786 M * matrixInProof_53 r x) := by
  refine ModuleRealization.FramesImpl.SubmoduleZModCondition_5.isUnitWittVector ?_
  have hs : (matrixInProof_786 M).BlockTriangular id := fun j l h => by simp only [matrixInProof_786, Matrix.of_apply, hu h, mul_zero]
  rw [Matrix.det_mul, Matrix.det_of_upperTriangular hs, matrixEqOne_9]
  simp [matrixInProof_786, hd]

theorem transvectionEqMatrix (hUI : U ⊆ windowRange p) (ok : SubringLamCondition p (gam U) lam) (hξ : LamGamCondition S U lam m ξ)
    (hc : AntitoneCondition (m + 1) c) (hic : CastSuccSuccCondition p (gam_2 c U)) (hZImpl : IsUniformLocal fun ω α => Z α ω) (x : WittVectorSubfieldCarrier p)
    (M : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittVectorSubfieldCarrier p)) (i : Fin r) (y : WittVectorSubfieldCarrier p)
    (hM : M.BlockTriangular id ∧ (∀ j, M j j = 1) ∧
      ξ Z (matrixInProof_786 M * matrixInProof_53 r x) (evalEqZero_2 (m + 1) c) = ξ Z (matrixInProof_53 r x) (evalEqZero_2 (m + 1) c)) :
    (transvection i.castSucc i.succ y * M).BlockTriangular id ∧
      (∀ j, (transvection i.castSucc i.succ y * M) j j = 1) ∧
      ξ Z (matrixInProof_786 (transvection i.castSucc i.succ y * M) * matrixInProof_53 r x) (evalEqZero_2 (m + 1) c) =
        ξ Z (matrixInProof_53 r x) (evalEqZero_2 (m + 1) c) := by
  obtain ⟨hu, hd, hm⟩ := hM
  refine ⟨(transvectionCastSucc i y).mul hu, fun j => ?_, ?_⟩
  · by_cases hj : j = i.castSucc
    · subst hj
      have h0 : M i.succ i.castSucc = 0 := hu (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
      rw [transvection_mul_apply_same, h0, mul_zero, add_zero, hd]
    · rw [transvection_mul_apply_of_ne (ha := hj), hd]
  · have hNeInProof : i.castSucc ≠ i.succ := ((show i.castSucc < i.succ from Fin.castSucc_lt_succ)).ne
    have hw := matrixInProof_764 hu hd x
    have hs := hξ.2.mvPolynomialDvdAeval Z (matrixInProof_786 M * matrixInProof_53 r x) (evalEqZero_2 (m + 1) c) i.castSucc i.succ 1 y hNeInProof hZImpl hw
      (fun k => subMembershipEqCell hUI ok hc hic i k)
    rw [pow_one] at hs
    rw [matrixEqTransvection_2 hu, Matrix.mul_assoc, transvectionEqUpdateRow]
    exact hs.trans hm

theorem matrixIdentity_349 (hU : IsOpen U) (hUI : U ⊆ windowRange p) (ok : SubringLamCondition p (gam U) lam) (hξ : LamGamCondition S U lam m ξ)
    (hc : AntitoneCondition (m + 1) c) (hic : CastSuccSuccCondition p (gam_2 c U)) (hZImpl : IsUniformLocal fun ω α => Z α ω) {x x' : WittVectorSubfieldCarrier p}
    (hx : x.coeff 0 = x'.coeff 0) :
    ξ Z (matrixInProof_53 r x) (evalEqZero_2 (m + 1) c) = ξ Z (matrixInProof_53 r x') (evalEqZero_2 (m + 1) c) := by
  obtain ⟨y, hy⟩ := ModuleRealization.FramesImpl.ArithmeticAllDegreesFormCondition_3.zDivisibility (x := x' - x) (by
    rw [← WittVector.constantCoeff_apply, map_sub, WittVector.constantCoeff_apply, WittVector.constantCoeff_apply,
      hx, sub_self])
  have hQ := matrixInProof_400 r (fun M => M.BlockTriangular id ∧ (∀ j, M j j = 1) ∧
      ξ Z (matrixInProof_786 M * matrixInProof_53 r x) (evalEqZero_2 (m + 1) c) = ξ Z (matrixInProof_53 r x) (evalEqZero_2 (m + 1) c))
    ⟨Matrix.blockTriangular_one, fun j => Matrix.one_apply_eq j, by rw [matrixEqOne_133, Matrix.one_mul]⟩
    (fun M i t hM => transvectionEqMatrix S hUI ok hξ hc hic hZImpl x M i t hM) y
  have hx' : x' = (p : WittVectorSubfieldCarrier p) * y + x := by rw [← hy]; ring
  rw [hx', ← matrixIdentity_46, ← matrixIdentity_938, hQ.2.2]

end ArtinLSeries.ProjectiveLineCones.BlockTriangularOneDetOfUpperTheory
