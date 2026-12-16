module
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.FinRotateSlice

@[expose] public section

open scoped BigOperators NNReal
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
namespace FinRotateCeilSubNatCastTheory
open BinaryForms BinaryForms.FinRotateCeilSubNatCastTheory SubmoduleSystem.Sub FiniteMassSubmoduleSystem MvPolynomialMatrixCarrier RadialMetricAction
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]
variable (P : ComputableIrreducibleCondition p M) {n : ℕ}
private theorem nBound_43 (m : ProjectiveVarietiesCondition n) (k : Fin 3) : m.1 k ≤ n := by
  have h := pEqRange m
  rw [Fin.sum_univ_three] at h
  fin_cases k <;> simp <;> omega
private theorem stepIff_5 {i : ℕ} {x : ProjectiveVarietiesCondition n → M.W} : x ∈ (differentialEqAevalAeval P n i).1 ↔ x ∈ (P.E n).1 ∧
    ∀ m : ProjectiveVarietiesCondition n, (fun _ => x m) ∈ (P.c.z.step (P.c.R - m.1 0 + if m.1 0 < i then 1 else 0)).1 := by
  rw [differentialEqAevalAeval, SubmoduleSystem.Sub.subMatrixEq, Submodule.mem_inf, iffEquivIdentity]

theorem stepIffLe : P.E n ≤ differentialEqAevalAeval P n 0 := fun x hx =>
  (stepIff_5 P).2 ⟨hx, fun m => by simpa using ((stepIff P).1 hx).1 m⟩
theorem valueEqZero_675 {x : ProjectiveVarietiesCondition n → M.W} (hx : x ∈ (differentialEqAevalAeval P n (n + 1)).1) {m : ProjectiveVarietiesCondition n} (hm : m.1 0 = 0) :
    x m = 0 := by
  simpa [hm, P.c.int.2.2, funext_iff] using ((stepIff_5 P).1 hx).2 m
theorem botIdentity_21 : differentialEqAevalAeval P 0 1 = ⊥ := eq_bot_iff.2 fun _ hx => (Submodule.mem_bot K).2 <| funext fun m =>
    valueEqZero_675 P hx (Nat.le_zero.1 (nBound_43 m 0))
theorem singleMatrixMem {g : Matrix (Fin 3) (Fin 3) K} (hg : g.det ≠ 0) (h₁ : g 1 = Pi.single 0 1) {z : M.F}
    {R : ℕ} {x : ProjectiveVarietiesCondition (n + 1) → M.W} (hx : x ∈ (subInProof_63 g z R (n + 1)).1) (h₀ : ∀ m, m.1 0 = 0 → x m = 0) :
    x ∘ up 0 ∈ (subInProof_63 g z R n).1 := by
  obtain ⟨y, hy, rfl⟩ := SubmoduleSystem.Sub.specIffTop.1 hx
  have hinv : g⁻¹ 0 = Pi.single 1 1 := funext fun k => by
    simpa [Matrix.mul_apply, h₁, Pi.single_apply, Matrix.one_apply, eq_comm] using
      congrFun (congrFun (Matrix.mul_nonsing_inv g hg.isUnit) 1) k
  have hq := arithmeticActionIdentity_64 hinv h₀
  rw [arithmeticActionEqY_2 hg] at hq
  refine ⟨y ∘ up 1, (iffEquivIdentity _ _).2 fun m => ?_, ?_⟩
  · simpa [algebraMapIdentity_54] using (iffEquivIdentity _ _).1 hy (up 1 m)
  · rw [hq, arithmeticActionIdentity_4, ← mulIdentity_107, Matrix.nonsing_inv_mul g hg.isUnit, matrixEqOne_22, arithmeticActionEqEval]
theorem addBound_161 : rank (differentialEqAevalAeval P (n + 1) (n + 2)) ≤ rank (P.E n) := by
  have hkerImpl : differentialEqAevalAeval P (n + 1) (n + 2) ⊓ SubmoduleSystem.Sub.comap (selImpl K (up (n := n) 0)) ⊥ = ⊥ := by
    refine eq_bot_iff.2 fun x hx => (Submodule.mem_bot K).2 (funext fun m => ?_)
    obtain ⟨hA, h0⟩ := Submodule.mem_inf.1 hx
    by_cases hm : m.1 0 = 0
    · exact valueEqZero_675 P hA hm
    · obtain ⟨m', rfl⟩ := neZeroLeLog hm
      exact congrFun ((arithmeticActionIdentity_7 _ x).symm.trans ((Submodule.mem_bot K).1 h0)) m'
  have hle : (differentialEqAevalAeval P (n + 1) (n + 2)).map (selImpl K (up (n := n) 0)) ≤ P.E n := by
    rintro _ ⟨x, hx, rfl⟩
    rw [arithmeticActionIdentity_7]
    obtain ⟨hE, hc⟩ := (stepIff_5 P).1 hx
    refine (stepIff P).2 ⟨fun m => ?_, fun j a => singleMatrixMem (matrixInProof_344 j a) (matrixInProof_392 j a)
      (((stepIff P).1 hE).2 j a) fun _ => valueEqZero_675 P hx⟩
    have := nBound_43 m 0
    simpa [algebraMapIdentity_54, show m.1 0 + 1 < n + 2 by omega, sub_add_eq_sub_sub] using hc (up 0 m)
  rw [rank_eq_rank_map_add_rank_inf_ker (selImpl K (up (n := n) 0)) _, hkerImpl, FiniteMassSubmoduleSystem.rank_bot, add_zero]
  exact strictMono_rank.monotone hle

def matrixGeneralLinearGroup {k : ℕ} (D : Data M k) : Data M k where
  g v := D.g v * !![1, 0; 0, -1]
  det v := by simpa [Matrix.det_mul, Matrix.det_fin_two_of] using D.det v
  pairwise_point_ne v w h := by simpa [Matrix.mul_apply, Fin.sum_univ_two] using D.pairwise_point_ne h
  z := D.z
  R := D.R
  int := D.int
variable [Infinite K]
def aevalNeIdeal : Data M (onePoint_7 p K).card := matrixGeneralLinearGroup (dataOfPoints (onePoint_7 p K) (onePoint_6 p P.H) ((p + 1) * P.c.R))
theorem onePointIdentity_39 : (aevalNeIdeal P).saturatedFiltration.fiber (1, 0) = onePointData (onePoint_7 p K) (onePoint_6 p P.H) ((p + 1) * P.c.R) OnePoint.infty := by
  rw [aevalNeIdeal, onePointData, addIdentity_63 _ (matrixGeneralLinearGroup _) !![1, 0; 0, -1] (by simp [Matrix.det_fin_two_of]) (fun _ => rfl) rfl]
  simp [homogeneousCoords]
theorem addIdentity_535 : (aevalNeIdeal P).sumR = (p + 1) * ((p + 1) * P.c.R) := onePointEqAdd_3 (M := M) (onePoint_6 p P.H) _
theorem matrixIdentity_638 (v : Fin (onePoint_7 p K).card) :
    ∃ j, ∃ c : K, matrixInProof_408 K j 0 = c • (aevalNeIdeal P).g v 0 ∧ (aevalNeIdeal P).z v = P.H j := by
  obtain ⟨t, hg, hz⟩ := yIdentity_4 (K := K) (onePointInfty_5 P) v
  have hg' : (aevalNeIdeal P).g v = toZeroMatrix (onePointEmbedding p t) * !![1, 0; 0, -1] := by rw [← hg]; rfl
  refine ⟨t, ?_⟩
  induction t using OnePoint.rec with
  | infty => exact ⟨-1, by rw [hg']; ext k; fin_cases k <;> simp [matrixInProof_408, toZeroMatrix, onePointEmbedding], hz⟩
  | coe s => exact ⟨1, by rw [hg']; ext k; fin_cases k <;> simp [matrixInProof_408, toZeroMatrix, onePointEmbedding, Algebra.algebraMap_eq_smul_one], hz⟩
theorem sliceMemAdd {i : ℕ} (hi : i ≤ n) {x : ProjectiveVarietiesCondition n → M.W} (hx : x ∈ (differentialEqAevalAeval P n i).1) {π}
    (hπ : AddSubmonoidFormIsHomogeneousData P.c (P.c.R - i) π) : (fun r => π (x (slice (finRotate 3) (Nat.sub_le n i) r))) ∈
      (mapDomainEqDegree (aevalNeIdeal P) (subInProof_30 P.c (P.c.R - i)) i (n - i + 1)).1 := by
  have hd := Nat.sub_le n i
  refine xMembership_17 (aevalNeIdeal P) ((iffEquivIdentity _ _).2 fun r => hπ.mem _) fun v => ?_
  obtain ⟨j, a, ha, hz⟩ := matrixIdentity_638 P v
  rw [hz, show (aevalNeIdeal P).R v = (p + 1) * P.c.R from rfl]
  refine mulAddMulAssocLe ((aevalNeIdeal P).det v) ha (fun _ _ hab => (P.H j).anti (by gcongr)) (n - i + 1) ?_
  set y := arithmeticAction M.W (matrixInProof_210 (matrixInProof_165 (K := K) p j 0)⁻¹ n) x
  have hxy : arithmeticAction M.W (matrixInProof_210 (matrixInProof_165 (K := K) p j 0) n) y = x := by
    rw [arithmeticActionIdentity_4, ← mulIdentity_107, Matrix.nonsing_inv_mul _ (matrixInProof_344 j 0).isUnit, matrixEqOne_22, arithmeticActionEqEval]
  have hs := (submatrixConditionMatrix (K := K) j).arithmeticActionIdentity_45 hd y
  rw [hxy] at hs
  refine ⟨fun r => π (y (slice (Equiv.swap 1 2) hd r)), (iffEquivIdentity _ _).2 fun r => ?_, ?_⟩
  · have h2 := sliceEqSub (σ := Equiv.swap 1 2) (hd := hd) (r := r)
    have h0 := sliceEqR (σ := Equiv.swap 1 2) (hd := hd) (r := r)
    rw [Equiv.swap_apply_right, Nat.sub_sub_self hi] at h2
    rw [show (Equiv.swap (1 : Fin 3) 2) 0 = 0 from rfl] at h0
    have h := stepEquiv P (j := j) (y := y) (m := slice (Equiv.swap 1 2) hd r) (by rwa [h2, hxy]) (by rwa [h2])
    rwa [h2, h0] at h
  · funext k
    rw [← Function.comp_apply (f := x), hs]
    simp [arithmeticActionEqSum, map_sum]
theorem addBound_331 {i : ℕ} (hi : i ≤ n) : rank (differentialEqAevalAeval P n i) ≤ rank (differentialEqAevalAeval P n (i + 1)) +
    rank (mapDomainEqDegree (aevalNeIdeal P) (subInProof_30 P.c (P.c.R - i)) i (n - i + 1)) := by
  obtain ⟨π, hπ⟩ := tEqPolynomial P.c (P.c.R - i)
  have hd := Nat.sub_le n i
  have hZImpl : differentialEqAevalAeval P n i ⊓ (piSubspace fun _ : Fin (n - i + 1) =>
      P.c.z.step ((P.c.R : ℝ) - (i : ℕ) + 1)).comap (selImpl K (slice (finRotate 3) hd)) ≤ differentialEqAevalAeval P n (i + 1) := by
    intro x hx
    obtain ⟨hc, hz⟩ := Submodule.mem_inf.1 hx
    rw [SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, arithmeticActionIdentity_7, iffEquivIdentity] at hz
    obtain ⟨hE, hm⟩ := (stepIff_5 P).1 hc
    refine (stepIff_5 P).2 ⟨hE, fun m => ?_⟩
    by_cases h : m.1 0 = i
    · have := nBound_43 m 0
      obtain ⟨r, rfl⟩ := isFiniteMeasureEqStep (finRotate 3) hd (m := m) (by rw [show (finRotate 3) 2 = 0 from rfl]; omega)
      simpa [h] using hz r
    · simpa [show m.1 0 < i + 1 ↔ m.1 0 < i by omega] using hm m
  have hle : (differentialEqAevalAeval P n i).map (selImpl K (slice (finRotate 3) hd)) ≤ mapDomainEqDegree (aevalNeIdeal P) (subInProof_30 P.c (P.c.R - i)) i (n - i + 1) ⊔
        piSubspace fun _ : Fin (n - i + 1) => P.c.z.step ((P.c.R : ℝ) - (i : ℕ) + 1) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [arithmeticActionIdentity_7]
    refine Submodule.mem_sup.2 ⟨_, sliceMemAdd P hi hx hπ, _, (iffEquivIdentity _ _).2 fun r => ?_,
      funext fun r => add_sub_cancel _ _⟩
    have h2 : (slice (finRotate 3) hd r).1 0 = i := by
      simpa [show (finRotate 3) 2 = 0 from rfl, Nat.sub_sub_self hi] using sliceEqSub (finRotate 3) hd r
    exact_mod_cast hπ.sub _ (by simpa [h2] using ((stepIff_5 P).1 hx).2 (slice (finRotate 3) hd r))
  exact (comapSubmoduleSupLeLe _ hle).trans (add_le_add_left (strictMono_rank.monotone hZImpl) _)
theorem onePointInfty :
    IsIntegerStepWithin (onePointData (onePoint_7 p K) (onePoint_6 p P.H) ((p + 1) * P.c.R) OnePoint.infty) ((p + 1) * ((p + 1) * P.c.R)) := by
  have h := (dataOfPoints (onePoint_7 p K) (onePoint_6 p P.H) ((p + 1) * P.c.R)).onePointInfty (p := homogeneousCoords OnePoint.infty) (by simp [homogeneousCoords])
  rwa [onePointEqAdd_3] at h
theorem stepBoundInProof_60 (i r : ℕ) :
    subInProof_30 P.c (P.c.R - i) ⊓ ((aevalNeIdeal P).saturatedFiltration.fiber (1, 0)).step ((aevalNeIdeal P).sumR - ((onePoint_7 p K).card * i + r : ℕ)) ≤
      P.AddSubmonoidIsFormCondition.step ((p ^ 2 + p + 1) * P.c.R - (i + r : ℕ)) := by
  have h := stepBoundInProof_28 P.c (onePointInfty P) (Fact.out : p.Prime).ne_zero
    (P.c.R - i) ((((p + 1) * ((p + 1) * P.c.R) : ℕ) : ℤ) - ((p + 1) * i + r : ℕ))
  rw [onePointIdentity_39, addIdentity_535, onePointEqAdd_2, ComputableIrreducibleCondition.AddSubmonoidIsFormCondition]
  convert h using 3 <;> push_cast <;> ring
omit [Fact p.Prime] [Algebra (ZMod p) K] [Infinite K] in
private theorem rangeIdentity_148 (n : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ i ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n - i + 1), f i r =
      ∑ d ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (d + 1), f i (d - i) := by
  rw [Finset.sum_range_diag_flip]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [show n + 1 - i = n - i + 1 by simp at hi; omega]
theorem rangeBound_12 (n : ℕ) : rank (P.E n) ≤ rank (differentialEqAevalAeval P n (n + 1)) +
    ∑ d ∈ Finset.range (n + 1), rank (P.AddSubmonoidIsFormCondition.step ((p ^ 2 + p + 1) * P.c.R - d)) := by
  have hSeqEqRange : ∀ k ≤ n + 1, rank (P.E n) ≤ rank (differentialEqAevalAeval P n k) +
      ∑ i ∈ Finset.range k, rank (mapDomainEqDegree (aevalNeIdeal P) (subInProof_30 P.c (P.c.R - i)) i (n - i + 1)) := fun k hk => by
    induction k with
    | zero => simpa using strictMono_rank.monotone (stepIffLe P)
    | succ k ih =>
      rw [Finset.sum_range_succ]
      linarith [ih (by omega), addBound_331 P (n := n) (i := k) (by omega)]
  refine (hSeqEqRange (n + 1) le_rfl).trans (add_le_add le_rfl <|
    (Finset.sum_le_sum fun i _ => rangeBound_17 (aevalNeIdeal P) _ i (p := (1, 0)) (by simp) _).trans ?_)
  rw [rangeIdentity_148]
  refine Finset.sum_le_sum fun d _ => rangeBound_22 P.c (d + 1) (fun i hi => ?_) fun _ => inf_le_left
  simpa [show i + (d - i) = d by omega] using stepBoundInProof_60 P i (d - i)
end FinRotateCeilSubNatCastTheory
end ArithmeticProofFramework.ResidueGeometry
