import P.SiegelModularVarieties.ThetaSeriesAnalysis.SymLastCases
import P.SiegelModularVarieties.ThetaSeriesAnalysis.Const

set_option autoImplicit false
noncomputable section
namespace MixedSiegelBounds.C.SubmoduleValuationSubringCondition_3
open SiegelModularVarieties Matrix Complex SiegelOptimalBounds SiegelOptimalBounds.P
open SiegelModularVarieties.SequenceOfBlowupsCondition (submoduleInProof_9 sym submoduleInProof_11)
variable {g M : ℕ}

def Q (c : toLexInProof g M) (b : ℕ) (F : submoduleInProof_9 g → expSym g → ℂ) : Prop :=
  (∀ v ∈ mvPowerSeries g, ExpExpSymCondition (F v)) ∧ valuationSubringInProof (inlInrSubmodule M) b fun v => inrInl M c (F v) v / powerSeries M v
def subDep (M : ℕ) (v : submoduleInProof_9 g) (i : Option (Fin g)) (u : expSym g) : ℂ := i.elim 1 fun i => unitsEqMul M v i u
variable {c : toLexInProof g M} {b b' : ℕ} {F F' : submoduleInProof_9 g → expSym g → ℂ}
theorem Q.mono (h : Q c b F) (hb : b ≤ b' := by norm_num) : Q c b' F := ⟨h.1, h.2.mono hb⟩
theorem Q.congr (h : Q c b F) (e : ∀ v ∈ mvPowerSeries g, ∀ u, F' v u = F v u) : Q c b F' :=
  ⟨fun v hvImpl => by rw [funext (e v hvImpl)]; exact h.1 v hvImpl, h.2.congr fun v hvImpl => by rw [funext (e v hvImpl)]⟩
variable (schemeSetting : ExpSymExpCondition)
include schemeSetting
theorem Q.add (h : Q c b F) (h' : Q c b F') : Q c b fun v u => F v u + F' v u :=
  ⟨fun v hvImpl => addGt_5 schemeSetting (h.1 v hvImpl) (h'.1 v hvImpl), (h.2.add h'.2).congr fun v hvImpl => by
    rw [(inrInl_12 schemeSetting M c).add' (vMembership_6 schemeSetting hvImpl) (h.1 v hvImpl) (h'.1 v hvImpl), add_div]⟩
theorem Q.mul (h : Q c b F) (a : inlInr_2 g M ⊕ (Fin g × Fin g) ⊕ Fin g × Fin g) : Q c (b + 1) fun v u => inlInrSubmodule M a v * F v u :=
  ⟨fun v hvImpl => mulEqHasAntidiagonal_2 schemeSetting (expSymGtZ schemeSetting _) (h.1 v hvImpl), (h.2.mul (valuationSubringInProof.existsArithmeticAbelianHeights a)).congr fun v hvImpl => by
    rw [(inrInl_12 schemeSetting M c).coeffMemW]; ring⟩
theorem Q.h (h : Q c b F) (i j : Fin g) : Q c (b + 1) fun v u => prodMemF M v i j * F v u := h.mul schemeSetting (.inr (.inr (i, j)))
theorem rep (mvPolynomialSubring : SubmoduleNonnegativeCondition) (hM : submoduleInProof_23 g M) (h : ∀ a, Q c b fun v u => subDep M v a u * F v u) (i : Option (Fin g)) :
    Q c (b + 1) fun v u => aevalEqZero i u * F v u := by
  rcases i with _ | i
  · exact (h none).mono b.le_succ
  have e : ∀ v ∈ mvPowerSeries g, (fun u => aevalEqZero (some i) u * F v u) = fun u => ∑ a, intermediateFieldPowerSeries M v a i * (subDep M v (some a) u * F v u) :=
    fun v hvImpl => funext fun u => by
      have : u ᵥ* (intermediateFieldPowerSeries M v)⁻¹ ᵥ* intermediateFieldPowerSeries M v = u := by
        rw [vecMul_vecMul, nonsing_inv_mul _ ((mvPolynomialSubring g M hM).2.2 v hvImpl).2.1.isUnit, vecMul_one]
      simp only [← mul_assoc, ← Finset.sum_mul]
      have k : u i = ∑ a, unitsEqMul M v a u * intermediateFieldPowerSeries M v a i := (congrFun this i).symm
      have k' : u i = ∑ a, intermediateFieldPowerSeries M v a i * unitsEqMul M v a u := k.trans (Finset.sum_congr rfl fun a _ => mul_comm _ _)
      exact congrArg (· * F v u) k'
  refine ⟨fun v hvImpl => ?_, (valuationSubringInProof.mprInProof Finset.univ fun a => (h (some a)).2.mul (valuationSubringInProof.existsArithmeticAbelianHeights (.inr (.inl (a, i))))).congr fun v hvImpl => ?_⟩
  · beta_reduce
    rw [e v hvImpl]
    exact sumGt_10 schemeSetting _ fun a => mulEqHasAntidiagonal_2 schemeSetting (expSymGtZ schemeSetting _) ((h _).1 v hvImpl)
  · beta_reduce
    rw [e v hvImpl, (inrInl_12 schemeSetting M c).mprInProof schemeSetting (vMembership_6 schemeSetting hvImpl) _ _ fun a => (h (some a)).1 v hvImpl, Finset.sum_div]
    exact Finset.sum_congr rfl fun a _ => by simp only [inlInrSubmodule, Sum.elim_inr, Sum.elim_inl]; ring

theorem castAddEqV (jt : SubmoduleInrInlCondition) (hM : submoduleInProof_23 g M) (i j k l : Option (Fin g)) :
    Q c 91 fun v u => subDep M v i u * subDep M v j u * subDep M v k u * subDep M v l u := by
  have r : ∀ {f : submoduleInProof_9 g → ℂ}, valuationSubringInProof (primrecGtUnpair_2 M) 90 f → valuationSubringInProof (inlInrSubmodule M) 90 f := valuationSubringInProof.rename .inl fun _ => rfl
  have q0 : Q c 1 fun _ _ => 1 := ⟨fun _ _ => expSym_11 schemeSetting, valuationSubringInProof.existsArithmeticAbelianHeights (φ := inlInrSubmodule M) (.inl (.inl c))⟩
  have q1Impl : ∀ i, Q c 1 fun v u => unitsEqMul M v i u := fun i =>
    ⟨fun v _ => inrInlSubmodule schemeSetting M v i, valuationSubringInProof.existsArithmeticAbelianHeights (φ := inlInrSubmodule M) (.inl (.inr (.inl (c, i))))⟩
  have p2 : ∀ i j, Q c 90 fun v u => w2Impl M v i j u := fun i j =>
    ⟨fun v _ => subGtSchemeSetting schemeSetting v i j, r (jt g M hM c i j i i).1⟩
  have p3Impl : ∀ i j k, Q c 90 fun v u => submoduleExpSym M v i j k u := fun i j k =>
    ⟨fun v _ => schemeSettingSubGt schemeSetting v i j k, r (jt g M hM c i j k i).2.1⟩
  have primrecGtPair : ∀ i j k l, Q c 90 fun v u => submoduleInProof_20 M v i j k l u := fun i j k l =>
    ⟨fun v _ => schemeSettingSubGt_2 schemeSetting v i j k l, r (jt g M hM c i j k l).2.2⟩
  have q2Impl : ∀ i j, Q c 90 fun v u => unitsEqMul M v i u * unitsEqMul M v j u := fun i j =>
    ((p2 i j).add schemeSetting (q0.h schemeSetting i j).mono).congr fun v _ u => by simp only [w2Impl]; ring
  have q3Impl : ∀ i j k, Q c 90 fun v u => unitsEqMul M v i u * unitsEqMul M v j u * unitsEqMul M v k u := fun i j k =>
    ((p3Impl i j k).add schemeSetting ((((q1Impl k).h schemeSetting i j).add schemeSetting ((q1Impl j).h schemeSetting i k)).add schemeSetting ((q1Impl i).h schemeSetting j k)).mono).congr
      fun v _ u => by simp only [submoduleExpSym]; ring
  have s : ∀ i j k l, Q c 91 fun v u => prodMemF M v i j * w2Impl M v k l u + prodMemF M v k l * w2Impl M v i j u +
      prodMemF M v i j * (prodMemF M v k l * 1) := fun i j k l =>
    (((p2 k l).h schemeSetting i j).add schemeSetting ((p2 i j).h schemeSetting k l)).add schemeSetting ((q0.h schemeSetting k l).h schemeSetting i j).mono
  have q4Impl : ∀ i j k l, Q c 91 fun v u => unitsEqMul M v i u * unitsEqMul M v j u * unitsEqMul M v k u * unitsEqMul M v l u := fun i j k l =>
    (((((primrecGtPair i j k l).mono (by norm_num)).add schemeSetting (s i j k l)).add schemeSetting (s i k j l)).add schemeSetting (s i l j k)).congr
      fun v _ u => by simp only [submoduleInProof_20, w2Impl]; ring
  rcases i with _ | i <;> rcases j with _ | j <;> rcases k with _ | k <;> rcases l with _ | l <;>
    simp only [subDep, Option.elim, mul_one, one_mul]
  exacts [q0.mono, (q1Impl _).mono, (q1Impl _).mono, (q2Impl _ _).mono, (q1Impl _).mono, (q2Impl _ _).mono, (q2Impl _ _).mono, (q3Impl _ _ _).mono,
    (q1Impl _).mono, (q2Impl _ _).mono, (q2Impl _ _).mono, (q3Impl _ _ _).mono, (q2Impl _ _).mono, (q3Impl _ _ _).mono, (q3Impl _ _ _).mono, q4Impl _ _ _ _]

theorem subDepRep (mvPolynomialSubring : SubmoduleNonnegativeCondition) (jt : SubmoduleInrInlCondition) : SubmoduleValuationSubringCondition_3 := by
  intro g M hM c i j k l
  have a1 : ∀ j k l, Q c 92 fun v u => aevalEqZero i u * (subDep M v j u * subDep M v k u * subDep M v l u) := fun j k l =>
    rep schemeSetting mvPolynomialSubring hM (fun a => (castAddEqV schemeSetting jt hM a j k l).congr fun _ _ _ => by ring) i
  have a2 : ∀ k l, Q c 93 fun v u => aevalEqZero j u * (aevalEqZero i u * subDep M v k u * subDep M v l u) := fun k l =>
    rep schemeSetting mvPolynomialSubring hM (fun a => (a1 a k l).congr fun _ _ _ => by ring) j
  have a3 : ∀ l, Q c 94 fun v u => aevalEqZero k u * (aevalEqZero i u * aevalEqZero j u * subDep M v l u) := fun l =>
    rep schemeSetting mvPolynomialSubring hM (fun a => (a2 a l).congr fun _ _ _ => by ring) k
  have a4Impl : Q c 95 fun _ u => aevalEqZero l u * (aevalEqZero i u * aevalEqZero j u * aevalEqZero k u) :=
    rep schemeSetting mvPolynomialSubring hM (fun a => (a3 a).congr fun _ _ _ => by ring) l
  have ackBound_2 : Q c 95 fun _ u => aevalEqZero i u * aevalEqZero j u * aevalEqZero k u * aevalEqZero l u := a4Impl.congr fun _ _ _ => by ring
  exact ackBound_2.2.mono

end MixedSiegelBounds.C.SubmoduleValuationSubringCondition_3
