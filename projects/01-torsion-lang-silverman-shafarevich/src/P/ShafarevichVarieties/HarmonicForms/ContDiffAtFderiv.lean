import P.ShafarevichVarieties.HarmonicForms.ContDiffAtPull
set_option autoImplicit false

noncomputable section
open Filter Topology Complex
open scoped ContDiff

namespace ProjectiveVarieties.Hodge
namespace E1Impl
variable {n : ℕ} {F F' : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedSpace ℂ F'] [IsScalarTower ℝ ℂ F']

def evalIdentity_12 (c : ℂ) (j : Fin n) : (E n →L[ℝ] F) →L[ℝ] F :=
  (1 / 2 : ℂ) • (ContinuousLinearMap.apply ℝ F (Pi.single j 1) + c • ContinuousLinearMap.apply ℝ F (Pi.single j I))
theorem evalIdentityEqSingle (c : ℂ) (j : Fin n) (L : E n →L[ℝ] F) : evalIdentity_12 c j L = (1 / 2 : ℂ) • (L (Pi.single j 1) + c • L (Pi.single j I)) := rfl
def pderivEqTotalDegree (c : ℂ) (j : Fin n) (f : E n → F) (y : E n) : F := evalIdentity_12 c j (fderiv ℝ f y)

variable {c c' : ℂ} {j k : Fin n} {f : E n → F} {y : E n}

theorem aevalDistinct {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : E n → X} (h : ContDiffAt ℝ ∞ f y) : HasFDerivAt f (fderiv ℝ f y) y :=
  (h.differentiableAt (by simp)).hasFDerivAt
theorem contDiffAtFderiv {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : E n → X} (h : ContDiffAt ℝ ∞ f y) : ContDiffAt ℝ ∞ (fderiv ℝ f) y :=
  h.fderiv_right (m := ∞) le_rfl
theorem contDiffAtGt_7 (T : F →L[ℂ] F') (h : ContDiffAt ℝ ∞ f y) : ContDiffAt ℝ ∞ (fun z => T (f z)) y :=
  (T.restrictScalars ℝ).contDiff.contDiffAt.comp y h
theorem contDiffAtGt_11 {φ : E n → ℂ} (hφ : ContDiffAt ℝ ∞ φ y) (h : ContDiffAt ℝ ∞ f y) : ContDiffAt ℝ ∞ (fun z => φ z • f z) y := hφ.smul h
theorem contDiffAtInProof_13 (h : ContDiffAt ℝ ∞ f y) : ContDiffAt ℝ ∞ (pderivEqTotalDegree c j f) y :=
  (evalIdentity_12 (F := F) c j).contDiff.contDiffAt.comp y (contDiffAtFderiv h)

theorem fderivRestrictScalarsGt (T : F →L[ℂ] F') (h : ContDiffAt ℝ ∞ f y) : pderivEqTotalDegree c j (fun z => T (f z)) y = T (pderivEqTotalDegree c j f y) := by
  have e : fderiv ℝ (fun z => T (f z)) y = (T.restrictScalars ℝ).comp (fderiv ℝ f y) :=
    ((T.restrictScalars ℝ).hasFDerivAt.comp y (aevalDistinct h)).fderiv
  rw [pderivEqTotalDegree, e, pderivEqTotalDegree, evalIdentityEqSingle, evalIdentityEqSingle, map_smul, map_add, map_smul]
  rfl

theorem posDefInProof_2 {J : Type} [Fintype J] {g : J → E n → F} (h : ∀ s, ContDiffAt ℝ ∞ (g s) y) :
    pderivEqTotalDegree c j (fun z => ∑ s, g s z) y = ∑ s, pderivEqTotalDegree c j (g s) y := by
  rw [pderivEqTotalDegree, (HasFDerivAt.fun_sum fun s _ => aevalDistinct (h s)).fderiv, map_sum]
  rfl

theorem univIdentity_18 {φ : E n → ℂ} (hφ : ContDiffAt ℝ ∞ φ y) (h : ContDiffAt ℝ ∞ f y) :
    pderivEqTotalDegree c j (fun z => φ z • f z) y = φ y • pderivEqTotalDegree c j f y + pderivEqTotalDegree c j φ y • f y := by
  rw [pderivEqTotalDegree, ((aevalDistinct hφ).fun_smul (aevalDistinct h)).fderiv]
  simp only [pderivEqTotalDegree, evalIdentityEqSingle, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  module

theorem pderivIdentity_15 [CompleteSpace F] (h : ContDiffAt ℝ ∞ f y) : pderivEqTotalDegree c j (pderivEqTotalDegree c' k f) y = pderivEqTotalDegree c' k (pderivEqTotalDegree c j f) y := by
  have e : ∀ c j, fderiv ℝ (pderivEqTotalDegree c j f) y = (evalIdentity_12 c j).comp (fderiv ℝ (fderiv ℝ f) y) := fun c j =>
    ((evalIdentity_12 (F := F) c j).hasFDerivAt.comp y (aevalDistinct (contDiffAtFderiv h))).fderiv
  have s := (h.isSymmSndFDerivAt (by simp)).eq
  rw [pderivEqTotalDegree, e, pderivEqTotalDegree, e]
  simp only [evalIdentityEqSingle, ContinuousLinearMap.comp_apply]
  rw [s (Pi.single k 1) (Pi.single j 1), s (Pi.single k 1) (Pi.single j I), s (Pi.single k I) (Pi.single j 1), s (Pi.single k I) (Pi.single j I)]
  module

theorem powerSeriesExpand (L : E n →L[ℝ] F) (X : E n) : L X = ∑ j, X j • evalIdentity_12 (-I) j L + ∑ j, starRingEnd ℂ (X j) • evalIdentity_12 I j L := by
  have e : X = ∑ j, ((X j).re • (Pi.single j 1 : E n) + (X j).im • (Pi.single j I : E n)) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply, Finset.sum_add_distrib]
  conv_lhs => rw [e, map_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_add, map_smul, map_smul, evalIdentityEqSingle, evalIdentityEqSingle, ← algebraMap_smul ℂ (X j).re, ← algebraMap_smul ℂ (X j).im]
  match_scalars <;> apply Complex.ext <;> simp <;> ring

theorem coeffIdentity_71 (ξ : E n →L[ℝ] ℂ) : ξ = ∑ j, evalIdentity_12 (-I) j ξ • totalDegreeEqElim j + ∑ j, evalIdentity_12 I j ξ • cjImpl (totalDegreeEqElim j) := by
  refine ContinuousLinearMap.ext fun X => ?_
  rw [powerSeriesExpand ξ X]
  simp [totalDegreeEqElim, cjImpl, mul_comm]

theorem evalIdentityIdentity_13 (X : E n →L[ℝ] E n) (j : Fin n) : totalDegreeEqElim j ∘L normLeSingle X = ∑ k, evalIdentity_12 I k (totalDegreeEqElim j ∘L X) • cjImpl (totalDegreeEqElim k) := by
  have a1 : ∀ k : Fin n, I • (Pi.single k 1 : E n) = Pi.single k I := fun k => by rw [← Pi.single_smul', smul_eq_mul, mul_one]
  have a2 : ∀ k : Fin n, I • (Pi.single k I : E n) = -Pi.single k 1 := fun k => by rw [← Pi.single_smul', smul_eq_mul, I_mul_I, Pi.single_neg]
  have a3 : ∀ w, (totalDegreeEqElim j ∘L normLeSingle X) w = (1 / 2 : ℂ) * (X w j + I * X (I • w) j) := fun w => by simp [totalDegreeEqElim, normLeSingle, Jm]; ring
  have a4Impl : ∀ w, (totalDegreeEqElim j ∘L X) w = X w j := fun _ => rfl
  have h1 : ∀ k, evalIdentity_12 (-I) k (totalDegreeEqElim j ∘L normLeSingle X) = 0 := fun k => by
    rw [evalIdentityEqSingle, a3, a3, a1, a2, map_neg, Pi.neg_apply]
    simp only [smul_eq_mul]
    linear_combination (1 / 4 * X (Pi.single k 1) j) * I_mul_I
  have h2 : ∀ k, evalIdentity_12 I k (totalDegreeEqElim j ∘L normLeSingle X) = evalIdentity_12 I k (totalDegreeEqElim j ∘L X) := fun k => by
    rw [evalIdentityEqSingle, evalIdentityEqSingle, a3, a3, a4Impl, a4Impl, a1, a2, map_neg, Pi.neg_apply]
    simp only [smul_eq_mul]
    linear_combination (-1 / 4 * X (Pi.single k 1) j) * I_mul_I
  rw [coeffIdentity_71 (totalDegreeEqElim j ∘L normLeSingle X)]
  simp only [h1, h2, zero_smul, Finset.sum_const_zero, zero_add]

omit [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] in
theorem equivPerm_3 {J : Type} [Fintype J] (u : J → J → F) (h : ∀ s t, u s t = -u t s) : ∑ s, ∑ t, u s t = 0 := by
  have e : ∑ s, ∑ t, u s t = -∑ s, ∑ t, u s t := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun t _ => h t s
  have e2 : (2 : ℂ) • ∑ s, ∑ t, u s t = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.2 e
  exact (smul_eq_zero.1 e2).resolve_left two_ne_zero

section gen
variable {J : Type} [Fintype J] (A : J → F →L[ℂ] F) (κ : J → ℂ) (ι : J → Fin n)
def matrixInProof_16 (f : E n → F) (y : E n) : F := ∑ s, A s (pderivEqTotalDegree (κ s) (ι s) f y)

theorem contDiffAtMatrix_2 (h : ContDiffAt ℝ ∞ f y) : ContDiffAt ℝ ∞ (matrixInProof_16 A κ ι f) y := ContDiffAt.sum fun s _ => contDiffAtGt_7 (A s) (contDiffAtInProof_13 h)
theorem matrixEqSum_38 (T : F →L[ℂ] F) (h : ContDiffAt ℝ ∞ f y) : matrixInProof_16 A κ ι (fun z => T (f z)) y = ∑ s, A s (T (pderivEqTotalDegree (κ s) (ι s) f y)) :=
  Finset.sum_congr rfl fun s _ => by rw [fderivRestrictScalarsGt T h]
theorem matrixIdentity_1174 {J' : Type} [Fintype J'] {g : J' → E n → F} (h : ∀ s, ContDiffAt ℝ ∞ (g s) y) :
    matrixInProof_16 A κ ι (fun z => ∑ s, g s z) y = ∑ s, matrixInProof_16 A κ ι (g s) y := by
  simp only [matrixInProof_16, posDefInProof_2 h, map_sum]
  exact Finset.sum_comm
theorem matrixIdentity_64 {φ : E n → ℂ} (hφ : ContDiffAt ℝ ∞ φ y) (h : ContDiffAt ℝ ∞ f y) :
    matrixInProof_16 A κ ι (fun z => φ z • f z) y = φ y • matrixInProof_16 A κ ι f y + ∑ s, pderivEqTotalDegree (κ s) (ι s) φ y • A s (f y) := by
  simp only [matrixInProof_16, univIdentity_18 hφ h, map_add, map_smul, Finset.sum_add_distrib, Finset.smul_sum]
theorem matrixIdentity_1180 {g : E n → F} (h : f =ᶠ[𝓝 y] g) : matrixInProof_16 A κ ι f y = matrixInProof_16 A κ ι g y := by
  simp only [matrixInProof_16, pderivEqTotalDegree, h.fderiv_eq]
theorem matrixIdentity_1205 (T : F →L[ℂ] F) (w : ℂ) (hT : ∀ s, T * A s - A s * T = w • A s) (h : ContDiffAt ℝ ∞ f y) :
    T (matrixInProof_16 A κ ι f y) - matrixInProof_16 A κ ι (fun z => T (f z)) y = w • matrixInProof_16 A κ ι f y := by
  rw [matrixEqSum_38 A κ ι T h, matrixInProof_16, map_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
  exact Finset.sum_congr rfl fun s _ => congrArg (fun S : F →L[ℂ] F => S (pderivEqTotalDegree (κ s) (ι s) f y)) (hT s)
theorem matrixEqSum_35 (T : F →L[ℂ] F) (w : J → ℂ) (hT : ∀ s, A s * T + T * A s = w s • 1) (h : ContDiffAt ℝ ∞ f y) :
    T (matrixInProof_16 A κ ι f y) + matrixInProof_16 A κ ι (fun z => T (f z)) y = ∑ s, w s • pderivEqTotalDegree (κ s) (ι s) f y := by
  rw [matrixEqSum_38 A κ ι T h, matrixInProof_16, map_sum, add_comm, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => congrArg (fun S : F →L[ℂ] F => S (pderivEqTotalDegree (κ s) (ι s) f y)) (hT s)
theorem matrixIdentity_1176 (T : F →L[ℂ] F) (hT : ∀ s, A s * T + T * A s = 0) (h : ContDiffAt ℝ ∞ f y) :
    matrixInProof_16 A κ ι (fun z => T (f z)) y = -T (matrixInProof_16 A κ ι f y) := by
  have := matrixEqSum_35 A κ ι T 0 (fun s => by rw [hT, Pi.zero_apply, zero_smul]) h
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero] at this
  exact eq_neg_of_add_eq_zero_right this
theorem matrixEqZero_173 [CompleteSpace F] (hA : ∀ s t, A s * A t + A t * A s = 0) (h : ContDiffAt ℝ ∞ f y) : matrixInProof_16 A κ ι (matrixInProof_16 A κ ι f) y = 0 := by
  have e := matrixIdentity_1174 A κ ι (g := fun s z => A s (pderivEqTotalDegree (κ s) (ι s) f z)) fun s => contDiffAtGt_7 (A s) (contDiffAtInProof_13 h)
  refine e.trans ?_
  simp only [fun s => matrixEqSum_38 A κ ι (A s) (contDiffAtInProof_13 (c := κ s) (j := ι s) h)]
  refine equivPerm_3 _ fun s t => ?_
  rw [pderivIdentity_15 h]
  exact eq_neg_of_add_eq_zero_left (congrArg (fun S : F →L[ℂ] F => S _) (hA t s))
theorem matrixIdentity_1313 (hA : ∀ s t, A s * A t + A t * A s = 0) {φ : E n → ℂ} (hφ : ContDiffAt ℝ ∞ φ y) (h : ContDiffAt ℝ ∞ f y) :
    matrixInProof_16 A κ ι (fun z => ∑ t, pderivEqTotalDegree (κ t) (ι t) φ z • A t (f z)) y = -∑ t, pderivEqTotalDegree (κ t) (ι t) φ y • A t (matrixInProof_16 A κ ι f y) := by
  rw [matrixIdentity_1174 A κ ι fun t => contDiffAtGt_11 (contDiffAtInProof_13 hφ) (contDiffAtGt_7 (A t) h)]
  have e : ∀ t, matrixInProof_16 A κ ι (fun z => pderivEqTotalDegree (κ t) (ι t) φ z • A t (f z)) y =
      -(pderivEqTotalDegree (κ t) (ι t) φ y • A t (matrixInProof_16 A κ ι f y)) + ∑ s, pderivEqTotalDegree (κ s) (ι s) (pderivEqTotalDegree (κ t) (ι t) φ) y • A s (A t (f y)) := fun t => by
    rw [matrixIdentity_64 A κ ι (contDiffAtInProof_13 hφ) (contDiffAtGt_7 (A t) h), matrixIdentity_1176 A κ ι (A t) (fun s => hA s t) h, smul_neg]
  refine (Finset.sum_congr rfl fun t _ => e t).trans ?_
  rw [Finset.sum_add_distrib, equivPerm_3, add_zero, Finset.sum_neg_distrib]
  intro s t
  rw [pderivIdentity_15 hφ, ← smul_neg]
  congr 1
  exact eq_neg_of_add_eq_zero_left (congrArg (fun S : F →L[ℂ] F => S _) (hA t s))
end gen

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : NormedAddCommGroupNormedSpaceCond n V)
def xiImpl : Fin n ⊕ Fin n → E n →L[ℝ] ℂ := Sum.elim totalDegreeEqElim fun j => cjImpl (totalDegreeEqElim j)
def isNonarchimedeanFactorial : Fin n ⊕ Fin n → ℂ := Sum.elim (fun _ => -I) fun _ => I
theorem fderivIdentity_20 : G.contDiffAtInProof_3 = matrixInProof_16 G.a (fun _ => -I) id := by
  funext f y
  exact Finset.sum_congr rfl fun j _ => by rw [pderivEqTotalDegree, evalIdentityEqSingle, primrecGtEncode, neg_smul, sub_eq_add_neg]; rfl
theorem addEqStarRingEnd : G.linearEquivOfLinearMap = matrixInProof_16 G.b (fun _ => I) id := rfl
theorem matrixIdentity_231 : G.contDiffAtInProof = matrixInProof_16 (fun s => G.e (xiImpl s)) isNonarchimedeanFactorial (Sum.elim id id) := by
  funext f y
  rw [NormedAddCommGroupNormedSpaceCond.contDiffAtInProof, fderivIdentity_20, addEqStarRingEnd, matrixInProof_16, matrixInProof_16, matrixInProof_16, Fintype.sum_sum_type]
  rfl
theorem fderivEqElim (φ : E n → ℂ) (z : E n) (u : V) : G.e (fderiv ℝ φ z) u = ∑ t, pderivEqTotalDegree (isNonarchimedeanFactorial t) (Sum.elim id id t) φ z • G.e (xiImpl t) u := by
  conv_lhs => rw [coeffIdentity_71 (fderiv ℝ φ z)]
  rw [Fintype.sum_sum_type]
  simp only [map_add, map_sum, map_smul, add_apply, sum_apply, smul_apply]
  rfl
theorem fderivEqSum_3 {W : E n → E n} {z : E n} (h : DifferentiableAt ℝ W z) (u : V) :
    G.flipCondition (fderiv ℝ W z) u = ∑ j, ∑ k, pderivEqTotalDegree I k (fun z => W z j) z • G.b k (G.a' j u) := by
  rw [NormedAddCommGroupNormedSpaceCond.flipCondition, sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : fderiv ℝ (fun z => W z j) z = totalDegreeEqElim j ∘L fderiv ℝ W z := ((totalDegreeEqElim j).hasFDerivAt.comp z h.hasFDerivAt).fderiv
  rw [evalIdentityIdentity_13, ← e]
  simp only [map_sum, map_smul, mul_apply_eq_comp, sum_apply, smul_apply]
  rfl
end E1Impl
open E1Impl

theorem singleCondition : DetPullCondition → SingleCondition → ContDiffAtCondition_2 := by
  intro _ aevalEqPolynomial n V _ _ _ G f y h
  have := FiniteDimensional.complete ℂ V
  obtain ⟨d1, -, -, -, -, -, wt, -⟩ := aevalEqPolynomial n V G
  have eeImpl : ∀ s t : Fin n ⊕ Fin n, G.e (xiImpl s) * G.e (xiImpl t) + G.e (xiImpl t) * G.e (xiImpl s) = 0 := fun s t => G.eeImpl _ _
  have bbImpl : ∀ s t, G.b s * G.b t + G.b t * G.b s = 0 := fun s t => G.eeImpl _ _
  have boundedDegreePolynomial : ∀ j k, G.b k * G.a' j + G.a' j * G.b k = 0 := fun j k => by
    refine (d1 (cjImpl (totalDegreeEqElim k)) (Pi.single j 1)).1.trans ?_
    have : cjImpl (totalDegreeEqElim k) (Pi.single j 1) - I * cjImpl (totalDegreeEqElim k) (I • Pi.single j 1) = 0 := by
      simp [cjImpl, totalDegreeEqElim, ← mul_assoc]
    rw [this, mul_zero, zero_smul]
  have n1 : G.N (G.contDiffAtInProof_3 f y) - G.contDiffAtInProof_3 (fun z => G.N (f z)) y = G.contDiffAtInProof_3 f y := by
    rw [fderivIdentity_20, matrixIdentity_1205 _ _ _ G.N 1 (fun j => (wt j).1) h, one_smul]
  have n2Impl : G.N (G.linearEquivOfLinearMap f y) - G.linearEquivOfLinearMap (fun z => G.N (f z)) y = -G.linearEquivOfLinearMap f y := by
    rw [addEqStarRingEnd, matrixIdentity_1205 _ _ _ G.N (-1) (fun j => (wt j).2.1) h, neg_one_smul]
  refine ⟨by rw [fderivIdentity_20]; exact contDiffAtMatrix_2 _ _ _ h, contDiffAtMatrix_2 G.b (fun _ => I) id h, by rw [matrixIdentity_231]; exact matrixEqZero_173 _ _ _ eeImpl h, matrixEqZero_173 G.b (fun _ => I) id bbImpl h,
    ?_, n1, n2Impl, ?_, fun X => ?_, fun φ hφ => ⟨?_, ?_⟩, fun φ hφ => matrixIdentity_64 G.b (fun _ => I) id hφ h, fun W hW => ?_⟩
  · rw [NormedAddCommGroupNormedSpaceCond.contDiffAtInProof, NormedAddCommGroupNormedSpaceCond.contDiffAtInProof, map_add, add_sub_add_comm, n1, n2Impl, sub_eq_add_neg]
  · rw [matrixIdentity_231, matrixIdentity_1205 _ _ _ G.h 1 (fun s => ?_) h, one_smul]
    rcases s with j | j
    · exact (wt j).2.2.2.2.1
    · exact (wt j).2.2.2.2.2.1
  · rw [matrixIdentity_231, matrixEqSum_35 _ _ _ (G.i X) (fun s => xiImpl s X) (fun s => G.condInr _ _) h, powerSeriesExpand (fderiv ℝ f y) X, Fintype.sum_sum_type]
    rfl
  · rw [matrixIdentity_231, matrixIdentity_64 _ _ _ hφ h, fderivEqElim]
  · simp only [fderivEqElim G φ]
    rw [matrixIdentity_231]
    exact matrixIdentity_1313 _ _ _ eeImpl hφ h
  · have hj : ∀ j, ContDiffAt ℝ ∞ (fun z => W z j) y := fun j => (totalDegreeEqElim j).contDiff.contDiffAt.comp y hW
    have a0 : ∀ j, matrixInProof_16 G.b (fun _ => I) id (fun z => G.a' j (f z)) y = -G.a' j (matrixInProof_16 G.b (fun _ => I) id f y) := fun j =>
      matrixIdentity_1176 _ _ _ _ (boundedDegreePolynomial j) h
    have lieLeNorm : ∀ w u, G.lieLeNorm w u = ∑ j, w j • G.a' j u := fun w u => by
      rw [(d1 0 w).2.2.2, sum_apply]; rfl
    rw [addEqStarRingEnd, fderivEqSum_3 G (aevalDistinct hW).differentiableAt, fderivEqSum_3 G (aevalDistinct hW).differentiableAt]
    constructor
    · simp only [lieLeNorm]
      rw [matrixIdentity_1174 _ _ _ fun j => contDiffAtGt_11 (hj j) (contDiffAtGt_7 (G.a' j) h), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have e := matrixIdentity_64 G.b (fun _ => I) id (hj j) (contDiffAtGt_7 (G.a' j) h)
      rw [a0, smul_neg] at e
      exact (congrArg (· + _) e).trans (neg_add_cancel_comm _ _)
    · have ev : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ W z :=
        ((hW.of_le (m := 1) (by exact_mod_cast le_top)).eventually (by simp)).mono fun z hz => hz.differentiableAt one_ne_zero
      rw [matrixIdentity_1180 _ _ _ (ev.mono fun z hz => fderivEqSum_3 G hz (f z)),
        matrixIdentity_1174 _ _ _ fun j => ContDiffAt.sum fun k _ => contDiffAtGt_11 (contDiffAtInProof_13 (hj j)) (contDiffAtGt_7 (G.b k) (contDiffAtGt_7 (G.a' j) h))]
      refine Finset.sum_congr rfl fun j _ => ?_
      refine (matrixIdentity_1313 G.b (fun _ => I) id bbImpl (hj j) (contDiffAtGt_7 (G.a' j) h)).trans ?_
      simp only [a0, map_neg, smul_neg, Finset.sum_neg_distrib, neg_neg]
      rfl

end ProjectiveVarieties.Hodge
