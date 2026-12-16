module
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.AddSubmonoidFormIsHomogeneousData
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.ScalarColumnImage

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
namespace FinRotateCeilSubNatCastTheory
open BinaryForms BinaryForms.FinRotateCeilSubNatCastTheory SubmoduleSystem.Sub FiniteMassSubmoduleSystem MvPolynomialMatrixCarrier
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

theorem onePointEqAdd_2 : (onePoint_7 p K).card = p + 1 := by
  simp [onePoint_7]
  exact (Fintype.card_option (α := ZMod p)).trans (by rw [ZMod.card])
theorem onePointEqAdd_3 (z : OnePoint K → M.F) (R : ℕ) : (dataOfPoints (onePoint_7 p K) z R).sumR = (p + 1) * R := by
  simp [Data.sumR, dataOfPoints, onePointEqAdd_2]

theorem yIdentity_4 {y : OnePoint (ZMod p) → M.F} {R : ℕ} (hy : ∀ t, IsIntegerStepWithin (y t) R) (v : Fin (onePoint_7 p K).card) :
    ∃ t, (dataOfPoints (onePoint_7 p K) (onePoint_6 p y) R).g v = toZeroMatrix (onePointEmbedding p t) ∧
      (dataOfPoints (onePoint_7 p K) (onePoint_6 p y) R).z v = y t := by
  obtain ⟨t, -, ht⟩ := Finset.mem_map.1 ((onePoint_7 p K).equivFin.symm v).2
  refine ⟨t, by rw [ht]; rfl, ?_⟩
  show roundedTruncation R (y (Function.invFun (onePointEmbedding p) _)) = y t
  rw [← ht, Function.leftInverse_invFun (onePointEmbedding p).injective t, (hy t).zIdentity]

variable (K) in
def matrixInProof_408 (j : OnePoint (ZMod p)) : Matrix (Fin 2) (Fin 2) K :=
  j.elim !![0, 1; 1, 0] fun s => !![1, algebraMap _ K s; 0, 1]
def mvPolynomialDvdAeval (a : K) : Matrix (Fin 3) (Fin 3) K := !![1, a, 0; 0, 1, 0; 0, 0, 1]

theorem matrixNeZero_57 (j : OnePoint (ZMod p)) : (matrixInProof_408 K j).det ≠ 0 := by
  induction j using OnePoint.rec <;> simp [matrixInProof_408, Matrix.det_fin_two]
theorem matrixInProof_344 (j : OnePoint (ZMod p)) (a : ZMod p) : (matrixInProof_165 (K := K) p j a).det ≠ 0 := by
  induction j using OnePoint.rec <;> simp [matrixInProof_165, Matrix.det_fin_three]
theorem matrixInProof_392 (j : OnePoint (ZMod p)) (a : ZMod p) : matrixInProof_165 (K := K) p j a 1 = Pi.single 0 1 := by
  induction j using OnePoint.rec <;> funext i <;> fin_cases i <;> simp [matrixInProof_165]
theorem matrixInProof_615 (j : OnePoint (ZMod p)) (a : ZMod p) :
    matrixInProof_165 (K := K) p j a = mvPolynomialDvdAeval (algebraMap _ K a) * matrixInProof_165 p j 0 := by
  induction j using OnePoint.rec <;> ext i k <;> fin_cases i <;> fin_cases k <;>
    simp [matrixInProof_165, mvPolynomialDvdAeval, Matrix.mul_apply, Fin.sum_univ_three]
theorem submatrixConditionMatrix (j : OnePoint (ZMod p)) :
    SubmatrixCondition (matrixInProof_165 (K := K) p j 0) (Equiv.swap 1 2) (finRotate 3) (matrixInProof_408 K j) := by
  unfold SubmatrixCondition
  induction j using OnePoint.rec <;> ext i k <;> fin_cases i <;> fin_cases k <;>
    simp [matrixInProof_165, matrixInProof_408, finRotate_apply, Equiv.swap_apply_of_ne_of_ne]
theorem submatrixConditionEquiv (a : K) : SubmatrixCondition (mvPolynomialDvdAeval a) 1 (Equiv.swap 0 1) !![a, 1; 1, 0] := by
  unfold SubmatrixCondition
  ext i k; fin_cases i <;> fin_cases k <;> simp [mvPolynomialDvdAeval, Equiv.swap_apply_of_ne_of_ne]
theorem arithmeticActionEqY_2 {g : Matrix (Fin 3) (Fin 3) K} (hg : g.det ≠ 0) {n : ℕ} (y : ProjectiveVarietiesCondition n → M.W) :
    arithmeticAction M.W (matrixInProof_210 g⁻¹ n) (arithmeticAction M.W (matrixInProof_210 g n) y) = y := by
  rw [arithmeticActionIdentity_4, ← mulIdentity_107, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hg), matrixEqOne_22,
      arithmeticActionEqEval]
private theorem sumMembership_23 {S : M.Sub Unit} {e : ℕ} (c : Fin e → K) {w : Fin e → M.W}
    (h : ∀ r, (fun _ => w r) ∈ S.1) : (fun _ => ∑ r, c r • w r) ∈ S.1 := by
  convert S.1.sum_mem (t := Finset.univ) fun r _ => S.1.smul_mem (c r) (h r) using 1
  funext; simp [Finset.sum_apply]
private theorem eMembership_8 {e : ℕ} {X : Fin e → M.Sub Unit} {w : Fin e → M.W} (hw : w ∈ (piSubspace X).1) :
    arithmeticAction M.W (symPowMatrix !![-1, 0; 0, (1 : K)] e) w ∈ (piSubspace X).1 := by
  rw [iffEquivIdentity] at hw ⊢
  intro i
  rw [arithmeticActionEqSum, Finset.sum_eq_single i (fun k _ hk => ?_) (by simp)]
  · exact (X i).1.smul_mem _ (hw i)
  · have h0 : rowPolynomial !![-1, 0; 0, (1 : K)] 0 = Polynomial.C (-1) * Polynomial.X := by simp [rowPolynomial]
    have h1 : rowPolynomial !![-1, 0; 0, (1 : K)] 1 = 1 := by simp [rowPolynomial]
    rw [show symPowMatrix !![-1, 0; 0, (1 : K)] e i k = 0 by
      simp only [symPowMatrix, h0, h1, one_pow, mul_one, mul_pow, ← Polynomial.C_pow,
          Polynomial.coeff_C_mul_X_pow]
      exact ite_eq_right_iff.2 fun h => absurd (Fin.ext h).symm hk, zero_smul]

variable (P : ComputableIrreducibleCondition p M) {n : ℕ}
theorem stepIff {x : ProjectiveVarietiesCondition n → M.W} : x ∈ (P.E n).1 ↔ (∀ m : ProjectiveVarietiesCondition n, (fun _ => x m) ∈ (P.c.z.step (P.c.R - m.1 0)).1) ∧
    ∀ j a, x ∈ (subInProof_63 (matrixInProof_165 p j a) (P.z j a) P.c.R n).1 := by
  simp only [ComputableIrreducibleCondition.E, SubmoduleSystem.Sub.subMatrixEq, Submodule.mem_inf, BinaryForms.ComapEqTruncTheory.iffKeyInf]
  rw [subInProof_63, matrixEqOne_22, SubmoduleSystem.Sub.matrixEqS, iffEquivIdentity]
def differentialEqAevalAeval (n i : ℕ) : M.Sub (ProjectiveVarietiesCondition n) :=
  P.E n ⊓ piSubspace fun m : ProjectiveVarietiesCondition n => P.c.z.step (P.c.R - m.1 0 + if m.1 0 < i then 1 else 0)
theorem stepSubLe {i : ℕ} {j : OnePoint (ZMod p)} {y : ProjectiveVarietiesCondition n → M.W}
    (hy : arithmeticAction M.W (matrixInProof_210 (matrixInProof_165 (K := K) p j 0) n) y ∈ (differentialEqAevalAeval P n i).1) (m : ProjectiveVarietiesCondition n) :
    (fun _ => y m) ∈ (P.c.z.step (P.c.R - m.1 1 + if m.1 1 < i then 1 else 0)).1 := by
  have hs : m.1 0 + m.1 1 + m.1 2 = n := by simpa [Fin.sum_univ_three] using pEqRange m
  obtain ⟨d, hd, hmdImpl⟩ : ∃ d, d ≤ n ∧ m.1 1 = n - d := ⟨n - m.1 1, Nat.sub_le _ _, by omega⟩
  obtain ⟨r, rfl⟩ := isFiniteMeasureEqStep (Equiv.swap 1 2) hd (m := m) (by simpa using hmdImpl)
  have e2 : y ∘ slice (Equiv.swap 1 2) hd = arithmeticAction M.W (symPowMatrix (matrixInProof_408 K j)⁻¹ (d + 1))
      (arithmeticAction M.W (matrixInProof_210 (matrixInProof_165 (K := K) p j 0) n) y ∘ slice (finRotate 3) hd) := by
    rw [(submatrixConditionMatrix j).arithmeticActionIdentity_45 hd y, arithmeticActionIdentity_4, ← matrixIdentity_16,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (matrixNeZero_57 j)), matrixEqOne_3,
      arithmeticActionEqEval]
  have hx := (iffEquivIdentity _ _).1 (Submodule.mem_inf.1 hy).2
  rw [show y (slice _ hd r) = _ from congrFun e2 r, arithmeticActionEqSum, hmdImpl]
  refine sumMembership_23 _ fun r' => ?_
  have h0 : (slice (finRotate 3) hd r').1 0 = n - d := by
    simpa [finRotate_apply] using sliceEqSub (finRotate 3) hd r'
  simpa [h0] using hx (slice (finRotate 3) hd r')
abbrev star (j : OnePoint (ZMod p)) : Data M (onePoint_7 p K).card := dataOfPoints (onePoint_7 p K) (onePoint_12 P.c.z P.z j) P.c.R
theorem arithmeticActionMatrix_2 {j : OnePoint (ZMod p)} {y : ProjectiveVarietiesCondition n → M.W}
    (hy : arithmeticAction M.W (matrixInProof_210 (matrixInProof_165 (K := K) p j 0) n) y ∈ (P.E n).1) {d : ℕ} (hd : d ≤ n) :
    arithmeticAction M.W (symPowMatrix (toZeroMatrix (K := K) OnePoint.infty) (d + 1)) (y ∘ slice (Equiv.swap 0 1) hd) ∈
      ((star P j).sections (d + 1)).1 := by
  refine BinaryForms.ComapEqTruncTheory.iffKeyInf.2 fun v => ?_
  obtain ⟨t, hg, hz⟩ : ∃ t, (star P j).g v = toZeroMatrix (onePointEmbedding p t) ∧ (star P j).z v = t.elim P.c.z (P.z j) :=
    yIdentity_4 (fun t => by induction t using OnePoint.rec; exacts [P.c.int, P.int j _]) v
  change _ ∈ ((piSubspace fun i : Fin (d + 1) => ((star P j).z v).step (P.c.R - (i : ℕ))).map
    (symPowMatrix ((star P j).g v) (d + 1))).1
  rw [hg, hz]
  induction t using OnePoint.rec
  · refine ⟨_, (iffEquivIdentity _ _).2 fun r => ?_, rfl⟩
    have h1 : (slice (Equiv.swap (0 : Fin 3) 1) hd r).1 1 = r := by
      simpa using sliceEqR (Equiv.swap (0 : Fin 3) 1) hd r
    have hc : arithmeticAction M.W (matrixInProof_210 (matrixInProof_165 (K := K) p j 0) n) y ∈ (differentialEqAevalAeval P n 0).1 :=
      Submodule.mem_inf.2 ⟨hy, (iffEquivIdentity _ _).2 fun m => by simpa using ((stepIff P).1 hy).1 m⟩
    simpa [h1] using stepSubLe P hc (slice (Equiv.swap 0 1) hd r)
  · rename_i s
    obtain ⟨w, hw, hwy⟩ := ((stepIff P).1 hy).2 j s
    rw [matrixInProof_615, mulIdentity_107, arithmeticActionIdentity] at hwy
    have hy' : arithmeticAction M.W (matrixInProof_210 (mvPolynomialDvdAeval (algebraMap _ K s)) n) w = y := by
      simpa [arithmeticActionEqY_2 (matrixInProof_344 j 0)] using congrArg (arithmeticAction M.W (matrixInProof_210 (matrixInProof_165 (K := K) p j 0)⁻¹ n)) hwy
    have hB : !![algebraMap (ZMod p) K s, 1; 1, 0] * toZeroMatrix OnePoint.infty =
        !![-1, 0; 0, 1] * toZeroMatrix (onePointEmbedding p (s : OnePoint (ZMod p))) := by
      ext i k; fin_cases i <;> fin_cases k <;> simp [toZeroMatrix, onePointEmbedding, Algebra.algebraMap_eq_smul_one]
    rw [← hy', (submatrixConditionEquiv _).arithmeticActionIdentity_45 hd w, arithmeticActionIdentity_4, ← matrixIdentity_16, hB, matrixIdentity_16, ← arithmeticActionIdentity_4]
    refine ⟨_, eMembership_8 ((iffEquivIdentity _ _).2 fun r => ?_), rfl⟩
    have h0 : (slice (1 : Equiv.Perm (Fin 3)) hd r).1 0 = r := by
      simpa using sliceEqR (1 : Equiv.Perm (Fin 3)) hd r
    simpa [h0] using (iffEquivIdentity _ _).1 hw (slice 1 hd r)

variable [Infinite K]
theorem stepEqStar (j : OnePoint (ZMod p)) (a : ℝ) :
    (P.H j).step a = ((star P j).saturatedHull ((star P j).sectionCoeffCountAt a)).subInProof_12 (toZeroMatrix OnePoint.infty) P.c :=
  IsL2Filtration.stepEqApp (SaturatedFiltration.stepGt_18 _ (by simp [matrixEqOne_2]) _) a
theorem onePointInfty_5 (j : OnePoint (ZMod p)) : IsIntegerStepWithin (P.H j) ((p + 1) * P.c.R) := by
  have hR := onePointEqAdd_3 (K := K) (p := p) (onePoint_12 P.c.z P.z j) P.c.R
  have hinf : (toZeroMatrix (K := K) OnePoint.infty).det ≠ 0 := by simp [matrixEqOne_2]
  generalize (p + 1) * P.c.R = N at hR ⊢
  refine ⟨fun a => by simp only [stepEqStar, Data.sectionCoeffCountAt, Int.ceil_intCast], ?_, ?_⟩ <;> rw [stepEqStar]
  · refine top_unique ?_
    calc ⊤ = (SaturatedFamily.const ⊤).subInProof_12 (toZeroMatrix OnePoint.infty) P.c := by rw [SaturatedFamily.constIdentity_5 hinf,
        TopIntSmulSubData.topIdentity_13]
      _ ≤ _ := SaturatedFamily.iSupMonoInfLeInfRightLe (c := P.c) (SaturatedFamily.iffIffConst.2 fun e => le_top.trans_eq (Data.topIdentity_5 _ ?_ e).symm)
    simp only [Data.sectionCoeffCountAt, hR, Int.ceil_neg, Int.floor_natCast]
    omega
  · refine bot_unique ?_
    calc _ ≤ (SaturatedFamily.const ⊥).subInProof_12 (toZeroMatrix OnePoint.infty) P.c := SaturatedFamily.iSupMonoInfLeInfRightLe (c := P.c) (SaturatedFamily.iffIffConst.2 fun e => ?_)
      _ = ⊥ := by rw [SaturatedFamily.constIdentity_5 hinf, TopIntSmulSubData.botIdentity_8]
    have h0 : (star P j).sectionCoeffCountAt (N + 1) = 0 := by
      simp [Data.sectionCoeffCountAt, hR]
    rw [h0]
    exact (Data.botIdentity_3 _ e).trans_le bot_le
theorem stepEquiv {j : OnePoint (ZMod p)} {y : ProjectiveVarietiesCondition n → M.W} {m : ProjectiveVarietiesCondition n}
    (hy : arithmeticAction M.W (matrixInProof_210 (matrixInProof_165 (K := K) p j 0) n) y ∈ (differentialEqAevalAeval P n (m.1 1)).1) {π}
    (hπ : AddSubmonoidFormIsHomogeneousData P.c (P.c.R - m.1 1) π) :
    (fun _ => π (y m)) ∈ ((P.H j).step (((p + 1) * P.c.R : ℕ) - (m.1 1 + m.1 0 : ℕ))).1 := by
  have hs : m.1 0 + m.1 1 + m.1 2 = n := by simpa [Fin.sum_univ_three] using pEqRange m
  have hm : m.1 0 + m.1 1 ≤ n := by omega
  obtain ⟨r, hr⟩ := isFiniteMeasureEqStep (Equiv.swap 0 1) hm (m := m) (by simp [Equiv.swap_apply_of_ne_of_ne]; omega)
  have hz : ∀ i', (slice (Equiv.swap (0 : Fin 3) 1) hm i').1 1 = i' := fun i' => by
    simpa using sliceEqR (Equiv.swap (0 : Fin 3) 1) hm i'
  have hr1 : (r : ℕ) = m.1 1 := by rw [← hz r, hr]
  have hR := onePointEqAdd_3 (K := K) (p := p) (onePoint_12 P.c.z P.z j) P.c.R
  have hidx : (star P j).sectionCoeffCountAt (((p + 1) * P.c.R : ℕ) - (m.1 1 + m.1 0 : ℕ)) = m.1 0 + m.1 1 + 1 := by
    generalize (p + 1) * P.c.R = N at hR ⊢
    simp only [Data.sectionCoeffCountAt, hR, Int.ceil_sub_natCast, Int.ceil_natCast]
    omega
  have key := AddSubmonoidFormIsHomogeneousData.ltOrGeBotLeMem P.c (𝔟 := (star P j).saturatedHull (m.1 0 + m.1 1 + 1))
    (by simp [matrixEqOne_2]) (κ := y ∘ slice (Equiv.swap 0 1) hm) (i := r)
    (Data.leRflMonotoneLe _ le_rfl (arithmeticActionMatrix_2 P (Submodule.mem_inf.1 hy).1 hm))
    (fun i' => by simpa [hz,
        hr1] using stepSubLe P hy (slice (Equiv.swap 0 1) hm i')) (by rwa [hr1])
  rw [stepEqStar, hidx]
  simpa [hr] using key

end FinRotateCeilSubNatCastTheory
end ArithmeticProofFramework.ResidueGeometry
