module

public import P.BinaryFormInterpolation.NodeTaylorMatrices.NodeSub
public import P.BinaryFormInterpolation.NodeTaylorMatrices.InjectiveNode
public import P.BinaryFormInterpolation.NodeTaylorMatrices.EvalIdentity
public import P.BinaryFormInterpolation.NodeTaylorMatrices.RangeIff
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.SubS
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.ToFunElim
public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SubHI

@[expose] public section

noncomputable section

namespace ArtinLSeries.NodeInterpolation

open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry ArithmeticProofFramework.BinaryForms Matrix Polynomial RadialMetricAction

namespace TaylorMatrix

variable {A : ArithmeticGaussianGeometry} {k : ℕ} (node : Fin k → ℤ)

def subInProof_156 (z : Fin k → A.M.F) (b : ℕ) : A.M.Sub (Fin (2 * (2 * b)) × Fin k) :=
  subInProof_96 fun v (m : Fin (2 * (2 * b))) =>
    if (m : ℕ) < b then ⊥ else if (m : ℕ) < 3 * b then (z v).step (2 * (b : ℝ) - m) else ⊤

namespace ForallIffSumRangeAddTheory

open TaylorPowTaylorMulTheory

def toFunElim_12 {N : ℕ} (c s : ℕ) (h : c + s = N) : (Fin c × Fin k) ⊕ (Fin s × Fin k) ≃ Fin N × Fin k where
  toFun := Sum.elim (fun p => (⟨p.1.val, by have := p.1.isLt; omega⟩, p.2))
    (fun p => (⟨p.1.val + c, by have := p.1.isLt; omega⟩, p.2))
  invFun q := if hq : q.1.val < c then .inl (⟨q.1.val, hq⟩, q.2)
    else .inr (⟨q.1.val - c, by have := q.1.isLt; omega⟩, q.2)
  left_inv := by
    rintro (⟨j, i⟩ | ⟨j, i⟩)
    · simp
    · simp
  right_inv := by
    rintro ⟨⟨j, hj⟩, i⟩
    by_cases hq : j < c
    · simp [hq]
    · simp [hq]
      omega

def zMod_145 (b : ℕ) :
    ((Fin b × Fin k) ⊕ (Fin (2 * b) × Fin k)) ⊕ (Fin b × Fin k) ≃ Fin (2 * (2 * b)) × Fin k where
  toFun := Sum.elim (Sum.elim (fun p => (⟨p.1.val, by have := p.1.isLt; omega⟩, p.2))
      (fun p => (⟨p.1.val + b, by have := p.1.isLt; omega⟩, p.2)))
    (fun p => (⟨p.1.val + 3 * b, by have := p.1.isLt; omega⟩, p.2))
  invFun q := if hq : q.1.val < b then .inl (.inl (⟨q.1.val, hq⟩, q.2))
    else if hq' : q.1.val < 3 * b then .inl (.inr (⟨q.1.val - b, by omega⟩, q.2))
    else .inr (⟨q.1.val - 3 * b, by have := q.1.isLt; omega⟩, q.2)
  left_inv := by
    rintro ((⟨j, i⟩ | ⟨j, i⟩) | ⟨j, i⟩)
    · simp
    · have := j.isLt
      simp [show ¬ (j.val + b < b) by omega, show j.val + b < 3 * b by omega]
    · have := j.isLt
      simp [show ¬ (j.val + 3 * b < b) by omega, show ¬ (j.val + 3 * b < 3 * b) by omega]
  right_inv := by
    rintro ⟨⟨j, hj⟩, i⟩
    by_cases hq : j < b
    · simp [hq]
    · by_cases hq' : j < 3 * b
      · simp [hq, hq']
        omega
      · simp [hq, hq']
        omega

variable {W : Type*} [AddCommGroup W] [Module ℚ W]

def nodeInProof_7 {N : ℕ} (x : Fin N × Fin k → W) (n : ℕ) (v : Fin k) : W :=
  ∑ p, (algebraMapIdentity_3 node n v p.1 p.2 : ℚ) • x p

theorem valueEqZero_1091 {N : ℕ} (n : ℕ) (v : Fin k) : nodeInProof_7 node (0 : Fin N × Fin k → W) n v = 0 := by
  simp [nodeInProof_7]

theorem arithmeticActionEqNode (b : ℕ) (x : Fin (2 * b) × Fin k → W) (m : Fin (2 * b)) (v : Fin k) :
    arithmeticAction W (intMatrixCast ℚ (matrixInProof_55 node b)) x (m, v) = nodeInProof_7 node x m v := by
  rw [arithmeticActionEqSum]
  rfl

theorem nodeIdentity_5 {N c s : ℕ} (h : c + s = N) (x : Fin N × Fin k → W) (n : ℕ) (v : Fin k) :
    nodeInProof_7 node x n v = nodeInProof_7 node (x ∘ toFunElim_12 c s h ∘ Sum.inl) n v +
      ∑ p : Fin s × Fin k, (algebraMapIdentity_3 node n v (p.1 + c) p.2 : ℚ) • x (toFunElim_12 c s h (.inr p)) := by
  unfold nodeInProof_7
  rw [← (toFunElim_12 (k := k) c s h).sum_comp, Fintype.sum_sum_type]
  rfl

theorem nodeIdentity_6 (b : ℕ) (x : Fin (2 * (2 * b)) × Fin k → W) (n : ℕ) (v : Fin k) :
    nodeInProof_7 node x n v = nodeInProof_7 node (x ∘ zMod_145 b ∘ Sum.inl ∘ Sum.inl) n v +
      ∑ p : Fin (2 * b) × Fin k, (algebraMapIdentity_3 node n v (p.1 + b) p.2 : ℚ) • x (zMod_145 b (.inl (.inr p))) +
      ∑ p : Fin b × Fin k, (algebraMapIdentity_3 node n v (p.1 + 3 * b) p.2 : ℚ) • x (zMod_145 b (.inr p)) := by
  unfold nodeInProof_7
  rw [← (zMod_145 (k := k) b).sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type]
  rfl

theorem nodeEqRange_3 {N : ℕ} (y : Fin N × Fin k → W) (n s : ℕ) (v : Fin k) :
    ∑ p : Fin N × Fin k, (algebraMapIdentity_3 node n v (p.1 + s) p.2 : ℚ) • y p =
      ∑ q ∈ Finset.range (n + 1), (evalIdentity_12 node s q v : ℚ) • nodeInProof_7 node y (n - q) v := by
  simp_rw [nodeEqRange_2 node v n _ _ s, Int.cast_sum, Int.cast_mul, Finset.sum_smul, mul_smul]
  unfold nodeInProof_7
  simp_rw [Finset.smul_sum]
  exact Finset.sum_comm

theorem nodeEqRange_5 {N : ℕ} (y : Fin N × Fin k → W) (n s : ℕ) (v : Fin k) :
    ∑ p : Fin N × Fin k, (algebraMapIdentity_3 node (n + s) v (p.1 + s) p.2 : ℚ) • y p =
      ∑ q ∈ Finset.range (n + 1), (evalIdentity_12 node s (s + q) v : ℚ) • nodeInProof_7 node y (n - q) v := by
  simp_rw [nodeEqRange node v n _ _ s, Int.cast_sum, Int.cast_mul, Finset.sum_smul, mul_smul]
  unfold nodeInProof_7
  simp_rw [Finset.smul_sum]
  exact Finset.sum_comm

theorem yEqZero_26 (hinj : Function.Injective node) (b c s : ℕ) (h : c + s = 2 * b)
    (y : Fin s × Fin k → A.M.W) (hy : ∀ n < s, ∀ v, nodeInProof_7 node y n v = 0) : y = 0 := by
  let x : Fin (2 * b) × Fin k → A.M.W := Sum.elim 0 y ∘ (toFunElim_12 c s h).symm
  have hx : arithmeticAction A.M.W (intMatrixCast ℚ (matrixInProof_55 node b)) x = arithmeticAction A.M.W (intMatrixCast ℚ (matrixInProof_55 node b)) 0 := by
    rw [map_zero]
    funext mv
    rw [arithmeticActionEqNode, nodeIdentity_5 node h, Pi.zero_apply]
    have hl : x ∘ toFunElim_12 c s h ∘ Sum.inl = 0 := by
      funext p
      simp [x]
    have hr : ∀ p, x (toFunElim_12 c s h (.inr p)) = y p := fun p => by simp [x]
    simp only [hl, hr, valueEqZero_1091, zero_add]
    rw [nodeEqRange_3]
    refine Finset.sum_eq_zero fun q hq => ?_
    have hq' := Finset.mem_range.mp hq
    by_cases hqc : q < c
    · rw [evalIdentityEqZero_3 node _ hqc, Int.cast_zero, zero_smul]
    · have := mv.1.isLt
      rw [hy _ (by omega), _root_.smul_zero]
  have h0 : x = 0 := FinSubfieldOverData.injectiveArithmeticAction_2 (injectiveMatrix_19 node hinj b) hx
  funext p
  have := congrFun h0 (toFunElim_12 c s h (.inr p))
  simpa [x] using this

def subInProof_186 (z : A.M.F) (b m : ℕ) : A.M.Sub Unit :=
  if m < b then ⊥ else if m < 3 * b then z.step (2 * (b : ℝ) - m) else ⊤

theorem botIdentity_51 (z : A.M.F) {b m : ℕ} (h : m < b) : subInProof_186 z b m = ⊥ := by
  simp [subInProof_186, h]

theorem addEqStepInProof_3 (z : A.M.F) {b n : ℕ} (h : n < 2 * b) : subInProof_186 z b (n + b) = z.step ((b : ℝ) - n) := by
  rw [subInProof_186, if_neg (by omega), if_pos (by omega)]
  congr 1
  push_cast
  ring

theorem topIdentity_81 (z : A.M.F) {b m : ℕ} (h : 3 * b ≤ m) : subInProof_186 z b m = ⊤ := by
  rw [subInProof_186, if_neg (by omega), if_neg (by omega)]

theorem unfoldInProof_25 (z : A.M.F) (hz : A.IsFiniteStepGenerated z) (b m : ℕ) : A.IsStepGenerated (subInProof_186 z b m) := by
  unfold subInProof_186
  split_ifs
  · exact subInProof_21
  · exact hz.2 _
  · exact subInProof_24

theorem pullIffNode_3 (b : ℕ) (U : Fin k → Fin (2 * b) → A.M.Sub Unit)
    (x : Fin (2 * b) × Fin k → A.M.W) :
    x ∈ (pull node b (subInProof_96 U)).1 ↔
      ∀ v (m : Fin (2 * b)), (fun _ : Unit => nodeInProof_7 node x m v) ∈ (U v m).1 := by
  unfold pull subInProof_96
  simp only [SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, SubmoduleSystem.Sub.submoduleSystemIff, AnalyticOnNhdBallMapsToKroneckerData.iffEquivIdentity, arithmeticActionEqNode]

def submoduleInProof_553 (z : A.M.F) (b n : ℕ) : Submodule ℚ A.M.W :=
  (z.step ((b : ℝ) - n)).1.comap (LinearMap.pi fun _ : Unit => LinearMap.id)

theorem submoduleIffStep (z : A.M.F) (b n : ℕ) (y : A.M.W) :
    y ∈ submoduleInProof_553 z b n ↔ (fun _ : Unit => y) ∈ (z.step ((b : ℝ) - n)).1 := Iff.rfl

theorem monotoneSubmodule_7 (z : A.M.F) (b : ℕ) : Monotone (submoduleInProof_553 z b) := fun n n' h =>
  Submodule.comap_mono (SubmoduleSystem.Sub.iffIffConst.mp (z.anti (by
    have : (n : ℝ) ≤ n' := by exact_mod_cast h
    linarith)))

theorem pullIffNode_2 (b : ℕ) (z : Fin k → A.M.F) (y : Fin (2 * b) × Fin k → A.M.W) :
    y ∈ (pull node b (subInProof_64 z b)).1 ↔ ∀ v, ∀ n < 2 * b, nodeInProof_7 node y n v ∈ submoduleInProof_553 (z v) b n := by
  rw [show subInProof_64 z b = subInProof_96 fun v (m : Fin (2 * b)) => (z v).step ((b : ℝ) - m) from rfl,
    pullIffNode_3]
  simp only [submoduleIffStep]
  exact forall_congr' fun v => Fin.forall_iff

theorem pullIffNode (b : ℕ) (z : Fin k → A.M.F) (x : Fin (2 * (2 * b)) × Fin k → A.M.W) :
    x ∈ (pull node (2 * b) (subInProof_156 z b)).1 ↔
      ∀ v, ∀ m < 2 * (2 * b), (fun _ : Unit => nodeInProof_7 node x m v) ∈ (subInProof_186 (z v) b m).1 := by
  rw [subInProof_156, pullIffNode_3]
  exact forall_congr' fun v => Fin.forall_iff

theorem nodeIdentity_3 (b : ℕ) (x : Fin (2 * (2 * b)) × Fin k → W) {n : ℕ} (hn : n < b) (v : Fin k) :
    nodeInProof_7 node x n v = nodeInProof_7 node (x ∘ zMod_145 b ∘ Sum.inl ∘ Sum.inl) n v := by
  have hm : ∑ p : Fin (2 * b) × Fin k, (algebraMapIdentity_3 node n v (p.1 + b) p.2 : ℚ) •
      x (zMod_145 b (.inl (.inr p))) = 0 :=
    Finset.sum_eq_zero fun p _ => by rw [nodeEqZero_3 node v _ (by omega), Int.cast_zero, zero_smul]
  have hh : ∑ p : Fin b × Fin k, (algebraMapIdentity_3 node n v (p.1 + 3 * b) p.2 : ℚ) • x (zMod_145 b (.inr p)) = 0 :=
    Finset.sum_eq_zero fun p _ => by rw [nodeEqZero_3 node v _ (by omega), Int.cast_zero, zero_smul]
  rw [nodeIdentity_6, hm, hh, add_zero, add_zero]

theorem nodeEqRange_4 (b : ℕ) (x : Fin (2 * (2 * b)) × Fin k → W)
    (hL : x ∘ zMod_145 b ∘ Sum.inl ∘ Sum.inl = 0) {n : ℕ} (hn : n < 2 * b) (v : Fin k) :
    nodeInProof_7 node x (n + b) v = ∑ q ∈ Finset.range (n + 1),
      (evalIdentity_12 node b (b + q) v : ℚ) • nodeInProof_7 node (x ∘ zMod_145 b ∘ Sum.inl ∘ Sum.inr) (n - q) v := by
  have hh : ∑ p : Fin b × Fin k, (algebraMapIdentity_3 node (n + b) v (p.1 + 3 * b) p.2 : ℚ) •
      x (zMod_145 b (.inr p)) = 0 :=
    Finset.sum_eq_zero fun p _ => by rw [nodeEqZero_3 node v _ (by omega), Int.cast_zero, zero_smul]
  rw [nodeIdentity_6, hL, valueEqZero_1091, hh, zero_add, add_zero]
  exact nodeEqRange_5 node (x ∘ zMod_145 b ∘ Sum.inl ∘ Sum.inr) n b v

theorem pullIffZMod (hinj : Function.Injective node) (b : ℕ) (z : Fin k → A.M.F)
    (x : Fin (2 * (2 * b)) × Fin k → A.M.W) :
    x ∈ (pull node (2 * b) (subInProof_156 z b)).1 ↔
      x ∘ zMod_145 b ∘ Sum.inl ∘ Sum.inl = 0 ∧
        x ∘ zMod_145 b ∘ Sum.inl ∘ Sum.inr ∈ (pull node b (subInProof_64 z b)).1 := by
  have hc : ∀ v, ((fun q => (evalIdentity_12 node b (b + q) v : ℚ)) 0) ≠ 0 := fun v => by
    simpa using evalIdentityNeZero_7 node hinj v b
  rw [pullIffNode, pullIffNode_2]
  constructor
  · intro hx
    have hlowImpl : ∀ n < b, ∀ v, nodeInProof_7 node (x ∘ zMod_145 b ∘ Sum.inl ∘ Sum.inl) n v = 0 := by
      intro n hn v
      have := hx v n (by omega)
      rw [botIdentity_51 _ hn, AnalyticOnNhdBallMapsToKroneckerData.subIff_3] at this
      rw [← nodeIdentity_3 node b x hn]
      exact congrFun this ()
    have hL := yEqZero_26 node hinj b b b (by ring) _ hlowImpl
    refine ⟨hL, fun v => ?_⟩
    refine (SumRangeSuccSmulMemIffTheory.rangeIff_18 (submoduleInProof_553 (z v) b) (monotoneSubmodule_7 (z v) b)
      (fun q => (evalIdentity_12 node b (b + q) v : ℚ)) (hc v) _ _).mp ?_
    intro n hn
    have := hx v (n + b) (by omega)
    rw [addEqStepInProof_3 _ hn, nodeEqRange_4 node b x hL hn] at this
    exact this
  · rintro ⟨hL, hM⟩ v m hm
    rcases lt_or_ge m b with h1 | h1
    · rw [botIdentity_51 _ h1, AnalyticOnNhdBallMapsToKroneckerData.subIff_3, nodeIdentity_3 node b x h1, hL, valueEqZero_1091]
      rfl
    · rcases lt_or_ge m (3 * b) with h2 | h2
      · obtain ⟨n, rfl⟩ : ∃ n, m = n + b := ⟨m - b, by omega⟩
        rw [addEqStepInProof_3 _ (by omega), nodeEqRange_4 node b x hL (by omega)]
        exact (SumRangeSuccSmulMemIffTheory.rangeIff_18 (submoduleInProof_553 (z v) b) (monotoneSubmodule_7 (z v) b)
      (fun q => (evalIdentity_12 node b (b + q) v : ℚ)) (hc v) _ _).mpr
          (hM v) n (by omega)
      · rw [topIdentity_81 _ h2]
        exact Submodule.mem_top

theorem pullEqZMod (hinj : Function.Injective node) (b : ℕ) (z : Fin k → A.M.F) :
    pull node (2 * b) (subInProof_156 z b) =
      reindexSubspace (zMod_145 b) (directSumSubspace (directSumSubspace (⊥ : A.M.Sub (Fin b × Fin k)) (pull node b (subInProof_64 z b))) ⊤) := by
  refine (FinSubfieldOverData.sIdentityEq_4 _ fun x => ?_).symm
  rw [pullIffZMod node hinj, AnalyticOnNhdBallMapsToKroneckerData.inlIff, AnalyticOnNhdBallMapsToKroneckerData.inlIff, AnalyticOnNhdBallMapsToKroneckerData.subIff_3]
  simp only [SubmoduleSystem.Sub.subEqTop_6, Submodule.mem_top, and_true]
  rfl

theorem pullNode (b : ℕ) {z : Fin k → A.M.F} (hz : ∀ v, A.IsFiniteStepGenerated (z v)) :
    A.IsStepGenerated (pull node b (subInProof_64 z b)) :=
  comapSubmoduleSub _ (submoduleSystemSub_3 fun v => submoduleSystem fun m => (hz v).2 _)

theorem degIdentity_17 (d : ArakelovDegree A) (b : ℕ) (z : A.M.F) :
    ∑ m : Fin (2 * (2 * b)), d.deg (subInProof_186 z b m) = ∑ n : Fin (2 * b), d.deg (z.step ((b : ℝ) - n)) := by
  rw [Fin.sum_univ_eq_sum_range (fun m => d.deg (subInProof_186 z b m)),
    Fin.sum_univ_eq_sum_range (fun n => d.deg (z.step ((b : ℝ) - n))),
    show 2 * (2 * b) = b + (2 * b + b) by ring]
  simp only [Finset.sum_range_add]
  have h1 : ∑ m ∈ Finset.range b, d.deg (subInProof_186 z b m) = 0 :=
    Finset.sum_eq_zero fun m hm => by rw [botIdentity_51 _ (Finset.mem_range.mp hm), d.degEqZero]
  have h3 : ∑ m ∈ Finset.range b, d.deg (subInProof_186 z b (b + (2 * b + m))) = 0 :=
    Finset.sum_eq_zero fun m _ => by rw [topIdentity_81 _ (by omega), d.degEqZero_2]
  rw [h1, h3, zero_add, add_zero]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [add_comm b n, addEqStepInProof_3 _ (Finset.mem_range.mp hn)]

end ForallIffSumRangeAddTheory

open ForallIffSumRangeAddTheory TaylorPowTaylorMulTheory

theorem degIdentity_16 (d : ArakelovDegree A) (hinj : Function.Injective node) {b : ℕ} (hb : 1 ≤ b)
    {z : Fin k → A.M.F} (hz : ∀ v, A.IsFiniteStepGenerated (z v)) :
    d.deg (pull node (2 * b) (subInProof_156 z b)) = d.deg (pull node b (subInProof_64 z b)) ∧
      d.deg (subInProof_156 z b) = d.deg (subInProof_64 z b) := by
  constructor
  · have hΓ := pullNode node b hz
    rw [pullEqZMod node hinj, d.reindex _ _ (submoduleSystemDirectSumSubmodules (submoduleSystemDirectSumSubmodules subInProof_21 hΓ) subInProof_24),
      d.directSum _ _ (submoduleSystemDirectSumSubmodules subInProof_21 hΓ) subInProof_24, d.directSum _ _ subInProof_21 hΓ, d.degEqZero, d.degEqZero_2,
      zero_add, add_zero]
  · have hV : subInProof_64 z b = subInProof_96 fun v (m : Fin (2 * b)) => (z v).step ((b : ℝ) - m) := rfl
    have hD : subInProof_156 z b = subInProof_96 fun v (m : Fin (2 * (2 * b))) => subInProof_186 (z v) b m := rfl
    rw [hD, hV, subInProof_96, subInProof_96,
      d.subEqDeg fun v => submoduleSystem fun (m : Fin (2 * (2 * b))) => unfoldInProof_25 (z v) (hz v) b m,
      d.subEqDeg fun v => submoduleSystem fun (m : Fin (2 * b)) => (hz v).2 _]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [d.degIdentity_3 fun (m : Fin (2 * (2 * b))) => unfoldInProof_25 (z v) (hz v) b m,
      d.degIdentity_3 fun (m : Fin (2 * b)) => (hz v).2 _]
    exact degIdentity_17 d b (z v)

theorem nodeEqZero_2 (d : ArakelovDegree A) (hinj : Function.Injective node) :
    matrixPowerSeries node d 1 (subInProof_96 fun _ (m : Fin (2 * 1)) => if (m : ℕ) = 0 then ⊥ else ⊤) = 0 := by
  have hw : ∀ m : Fin (2 * 1), A.IsStepGenerated (if (m : ℕ) = 0 then (⊥ : A.M.Sub Unit) else ⊤) := fun m => by
    split_ifs
    · exact subInProof_21
    · exact subInProof_24
  have hdegImpl : ∀ m : Fin (2 * 1), d.deg (if (m : ℕ) = 0 then (⊥ : A.M.Sub Unit) else ⊤) = 0 := fun m => by
    split_ifs
    · exact d.degEqZero
    · exact d.degEqZero_2
  have h1 : d.deg (subInProof_96 fun _ (m : Fin (2 * 1)) => if (m : ℕ) = 0 then (⊥ : A.M.Sub Unit) else ⊤ :
      A.M.Sub (Fin (2 * 1) × Fin k)) = 0 := by
    rw [subInProof_96, d.subEqDeg fun v => submoduleSystem hw]
    exact Finset.sum_eq_zero fun v _ => by
      rw [d.degIdentity_3 hw]
      exact Finset.sum_eq_zero fun m _ => hdegImpl m
  have hsplit : ∀ x : Fin (2 * 1) × Fin k → A.M.W, ∀ v,
      nodeInProof_7 node x 0 v = nodeInProof_7 node (x ∘ toFunElim_12 1 1 rfl ∘ Sum.inl) 0 v := fun x v => by
    rw [nodeIdentity_5 node (c := 1) (s := 1) rfl x 0 v, Finset.sum_eq_zero, add_zero]
    intro p _
    rw [nodeEqZero_3 node v _ (by omega), Int.cast_zero, zero_smul]
  have hpullImpl : pull node 1 (subInProof_96 fun _ (m : Fin (2 * 1)) => if (m : ℕ) = 0 then ⊥ else ⊤) =
      reindexSubspace (toFunElim_12 1 1 rfl) (directSumSubspace (⊥ : A.M.Sub (Fin 1 × Fin k)) ⊤) := by
    refine (FinSubfieldOverData.sIdentityEq_4 _ fun x => ?_).symm
    rw [pullIffNode_3, AnalyticOnNhdBallMapsToKroneckerData.inlIff, AnalyticOnNhdBallMapsToKroneckerData.subIff_3]
    simp only [SubmoduleSystem.Sub.subEqTop_6, Submodule.mem_top, and_true]
    constructor
    · intro hL v m
      by_cases hm : (m : ℕ) = 0
      · rw [if_pos hm, AnalyticOnNhdBallMapsToKroneckerData.subIff_3, hm, hsplit]
        change (fun _ : Unit => nodeInProof_7 node ((fun i => x (toFunElim_12 1 1 rfl i)) ∘ Sum.inl) 0 v) = 0
        rw [hL, valueEqZero_1091]
        rfl
      · rw [if_neg hm]
        exact Submodule.mem_top
    · intro hx
      refine yEqZero_26 node hinj 1 1 1 rfl _ fun n hn v => ?_
      obtain rfl : n = 0 := by omega
      have := hx v ⟨0, by norm_num⟩
      rw [if_pos rfl, AnalyticOnNhdBallMapsToKroneckerData.subIff_3] at this
      exact (hsplit x v).symm.trans (congrFun this ())
  rw [matrixPowerSeries, h1, hpullImpl, d.reindex _ _ (submoduleSystemDirectSumSubmodules subInProof_21 subInProof_24), d.directSum _ _ subInProof_21 subInProof_24,
    d.degEqZero, d.degEqZero_2]
  norm_num

end TaylorMatrix

end ArtinLSeries.NodeInterpolation
