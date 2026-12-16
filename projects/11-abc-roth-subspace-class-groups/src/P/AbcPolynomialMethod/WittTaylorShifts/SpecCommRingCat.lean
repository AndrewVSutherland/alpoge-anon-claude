import P.AbcPolynomialMethod.WittTaylorShifts.Shift
import P.AbcPolynomialMethod.WittTaylorShifts.StepTerminationBy
import P.AbcPolynomialMethod.WittTaylorShifts.SelectSelectAddSelectNot
import P.AbcPolynomialMethod.WittTaylorShifts.EvalIdentity

section

noncomputable section

namespace ExplicitBounds.NumberFieldAbc.GrowthSteps.AdjugateFilterNeTheory

open MvPolynomial WittVectorDegrees ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials NumberFieldAbc.IsLocalRingIsAdicCompleteCondition
  NumberFieldAbc.IsLocalRingIsAdicCompleteCondition.ArithmeticSubmoduleMatrixCondition_3

section ExpSymSubmoduleValuationSubringData

variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [CharP K p] {s : ℕ}

def valuationLtOne_15 (f : Fin s → MvPolynomial (Fin s) (WittVector p K)) :
    Matrix (Fin s) (Fin s) (MvPolynomial (Fin s) K) :=
  Matrix.of fun i l => (pderiv l (f i)).map (WittVector.constantCoeff (p := p) (R := K))

variable {F : Type} [Field F] [Algebra (MvPolynomial (Fin s) K) F] [Algebra K F]
  [IsScalarTower K (MvPolynomial (Fin s) K) F]

def mvPolynomialInProof_74 (m k : ℕ) (l : Fin s) : SharpInequalityReduction.mvPolynomialInProof_51 F s m := if h : k < m then X (l, ⟨k, h⟩)
    else 0

def wittVector_75 (m : ℕ) (e : ℕ → Fin s → SharpInequalityReduction.mvPolynomialInProof_51 F s m) (l : Fin s) : WittVector p
    (SharpInequalityReduction.mvPolynomialInProof_51 F s m) :=
  SharpInequalityReduction.wittVector_41 p (C (algebraMap _ F (X l : MvPolynomial (Fin s) K)))
      fun k : Fin m => e k l

def algebraMapDet (f : Fin s → MvPolynomial (Fin s) (WittVector p K)) (k : ℕ) (i l : Fin s) : F :=
  ((algebraMap _ F (valuationLtOne_15 p f).det)⁻¹ * algebraMap _ F ((valuationLtOne_15 p f).adjugate i l)) ^ p ^ (k + 1)

def mvPolynomialEval_17 (f : Fin s → MvPolynomial (Fin s) (WittVector p K)) (m : ℕ)
    (e : ℕ → Fin s → SharpInequalityReduction.mvPolynomialInProof_51 F s m) (k : ℕ) (i : Fin s) : SharpInequalityReduction.mvPolynomialInProof_51 F
        s m :=
  ∑ l, C (algebraMapDet p f k i l) * (mvPolynomialInProof_74 m k l -
    (eval₂ (coeffEqSupport p K (SharpInequalityReduction.mvPolynomialInProof_51 F s m))
        (fun l' => subsemiringDep.algebraicIndependentEqZero k (wittVector_75 (K := K) p m e l')) (f l)).coeff (k + 1))

def arithmeticInProof_85 (f : Fin s → MvPolynomial (Fin s) (WittVector p K)) (m : ℕ) : ℕ → Fin s →
    SharpInequalityReduction.mvPolynomialInProof_51 F s m :=
  IsLocalRingIsAdicCompleteCondition.ArithmeticSubmoduleMatrixCondition_3.stepTerminationBy (mvPolynomialEval_17 p f m)

omit [Fact p.Prime] [CharP K p] [Algebra K F] [IsScalarTower K (MvPolynomial (Fin s) K) F] in
theorem subsemiringDepWittVector (m : ℕ) {e e' : ℕ → Fin s → SharpInequalityReduction.mvPolynomialInProof_51 F s m} {k : ℕ}
    (h : ∀ n < k, e n = e' n) (l : Fin s) :
    subsemiringDep.algebraicIndependentEqZero k (wittVector_75 (K := K) p m e l) = subsemiringDep.algebraicIndependentEqZero k (wittVector_75 (K := K) p m e' l) := by
  refine WittVector.ext fun n => ?_
  rw [IsLocalRingIsAdicCompleteCondition.ArithmeticSubmoduleMatrixCondition_3.subsemiringDepEqCoeff, IsLocalRingIsAdicCompleteCondition.ArithmeticSubmoduleMatrixCondition_3.subsemiringDepEqCoeff]
  split_ifs with hn
  · rcases n with _ | n
    · rfl
    · change (if h : n < m then e (⟨n, h⟩ : Fin m) l else 0) =
        (if h : n < m then e' (⟨n, h⟩ : Fin m) l else 0)
      split_ifs with hm
      · exact congrFun (h n (by omega)) l
      · rfl
  · rfl

omit [CharP K p] [IsScalarTower K (MvPolynomial (Fin s) K) F] in
theorem unfoldStepIdentity (f : Fin s → MvPolynomial (Fin s) (WittVector p K)) (m k : ℕ) :
    arithmeticInProof_85 (F := F) p f m k = mvPolynomialEval_17 p f m (arithmeticInProof_85 p f m) k := by
  unfold arithmeticInProof_85
  refine IsLocalRingIsAdicCompleteCondition.ArithmeticSubmoduleMatrixCondition_3.stepIdentity_26 _ (fun e e' k h => ?_) k
  unfold mvPolynomialEval_17
  have ht : (fun l' => subsemiringDep.algebraicIndependentEqZero k (wittVector_75 (K := K) p m e l')) =
      fun l' => subsemiringDep.algebraicIndependentEqZero k (wittVector_75 (K := K) p m e' l') :=
    funext (subsemiringDepWittVector p m h)
  rw [ht]

omit [CharP K p] in
theorem evalMemPow_2 {S : Type} [CommRing S] [CharP S p] [Algebra K S] (Ψ : MulCompatibleAddSubgroups S)
    (monotoneInProof_93 : Monotone Ψ.F) (hc : ∀ r : K, algebraMap K S r ∈ Ψ.F 0) (κ α β g : ℕ)
    (P : MvPolynomial (Fin s) (WittVector p K)) (hP : P.totalDegree ≤ g)
    (b : Fin s → WittVector p S)
    (j : ℕ) (hb0Impl : ∀ l, (b l).coeff 0 ∈ Ψ.F κ)
    (hb : ∀ l n, 1 ≤ n → n ≤ j → (b l).coeff n ∈ Ψ.F ((α * n - β : ℤ) * (p : ℤ) ^ n))
    (hbz : ∀ l n, j < n → (b l).coeff n = 0) (μ : ℤ) (h1 : (κ * g : ℤ) ≤ μ)
    (h2 : (κ * g - α + α * (j + 1) : ℤ) ≤ μ) (h3 : (κ * g - 2 * β + α * (j + 1) : ℤ) ≤ μ) :
    (eval₂ (coeffEqSupport p K S) b P).coeff (j + 1) ∈ Ψ.F (μ * (p : ℤ) ^ (j + 1)) := by
  classical
  have ball : ∀ a : ℕ, ∃ Φ : MulCompatibleAddSubgroups (WittVector p S), Monotone Φ.F ∧
      ∀ γ w, w ∈ Φ.F γ ↔ CoeffCondition_6 p Ψ a γ (j + 1) w := fun a =>
    ⟨wittVector_82 p monotoneInProof_93 a (j + 1), monotoneWittVector_3 monotoneInProof_93, fun _ _ => wittVectorIffCoeffCondition monotoneInProof_93⟩
  obtain ⟨Ψ₁, hWittVector_23, toAffineInProof_6⟩ := ball α
  obtain ⟨matrixMvPolynomial_41, hMonicIdentity_2, algebraMapInProof_171⟩ := ball 0
  have hp : (0 : ℤ) ≤ (p : ℤ) := Int.natCast_nonneg p
  have hWittVector_7 : ∀ (γ : ℤ) w, AnalyticAtCondition Ψ γ (j + 1) w → w ∈ Ψ₁.F γ :=
    fun γ w h => (toAffineInProof_6 γ w).2 (CoeffCondition_6.coeffCondition_11 monotoneInProof_93 h)
  have hWittVector_6 : ∀ (γ : ℤ) w, AnalyticAtCondition Ψ γ (j + 1) w → w ∈ matrixMvPolynomial_41.F γ :=
    fun γ w h => (algebraMapInProof_171 γ w).2 (CoeffCondition_6.coeffCondition_11 monotoneInProof_93 h)
  have shift : ∀ (γ : ℤ) w, AnalyticAtCondition Ψ γ (j + 1) w → w.coeff 0 = 0 → w ∈ Ψ₁.F (γ - α) :=
    fun γ w h h0 => (toAffineInProof_6 _ w).2 (CoeffCondition_6.coeffCondition_14 monotoneInProof_93 h h0)
  have hAddIdentity_36 : ∀ (γ : ℤ) w, w ∈ matrixMvPolynomial_41.F γ → AnalyticAtCondition Ψ γ (j + 1) w := fun γ w h k hk => by
    simpa using (algebraMapInProof_171 γ w).1 h k hk
  have hWittVectorEqBy_3 : ∀ (γ : ℤ) (t : S), t ∈ Ψ.F γ → AnalyticAtCondition Ψ γ (j + 1) (WittVector.teichmuller p t) := by
    intro γ t ht k _
    rcases k with _ | k
    · simpa using ht
    · simp
  have hcst : ∀ r : WittVector p K, AnalyticAtCondition Ψ 0 (j + 1) (coeffEqSupport p K S r) := by
    intro r k _
    rw [zero_mul, coeffEqSupport, WittVector.map_coeff]
    exact hc _
  set c := coeffEqSupport p K S with submoduleInProof_696
  have hc₁ : ∀ r, c r ∈ Ψ₁.F 0 := fun r => hWittVector_7 0 _ (hcst r)
  have hc₀ : ∀ r, c r ∈ matrixMvPolynomial_41.F 0 := fun r => hWittVector_6 0 _ (hcst r)
  obtain ⟨a, ha⟩ : ∃ a : Fin s → WittVector p S,
      ∀ o, a o = WittVector.teichmuller p ((b o).coeff 0) := ⟨_, fun _ => rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : Fin s → WittVector p S, ∀ o,
      h o = WittVector.mk p fun k => if k = 0 then 0 else (b o).coeff k := ⟨_, fun _ => rfl⟩
  have hSubsemiringDepEqAdd : ∀ o, b o = a o + h o := by
    intro o
    refine WittVector.ext fun k => ?_
    rw [WittVector.coeff_add_of_disjoint k (a o) (h o) ?_]
    · rcases k with _ | k
      · simp [ha, hh]
      · simp [ha, hh]
    · intro n
      rcases n with _ | n
      · right; simp [hh]
      · left; simp [ha]
  have ha₁ : ∀ o, a o ∈ Ψ₁.F ((κ : ℕ) : ℤ) := fun o => by
    rw [ha]; exact hWittVector_7 _ _ (hWittVectorEqBy_3 _ _ (hb0Impl o))
  have ha₀ : ∀ o, a o ∈ matrixMvPolynomial_41.F ((κ : ℕ) : ℤ) := fun o => by
    rw [ha]; exact hWittVector_6 _ _ (hWittVectorEqBy_3 _ _ (hb0Impl o))
  have hh₁ : ∀ o, h o ∈ Ψ₁.F (-((β : ℕ) : ℤ)) := by
    intro o
    refine (toAffineInProof_6 _ _).2 fun k _ => ?_
    rw [hh]
    simp only [WittVector.coeff_mk]
    split_ifs with hk0Impl
    · exact zero_mem _
    · obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
      by_cases hnj : n + 1 ≤ j
      · convert hb o (n + 1) (by omega) hnj using 2
        push_cast; ring
      · rw [hbz o (n + 1) (by omega)]
        exact zero_mem _
  obtain ⟨hPa, hrem⟩ := evalMembership_4 c Ψ₁ κ β g a h P hWittVector_23 hc₁
    (fun o => ⟨ha₁ o, hh₁ o⟩) hP
  have hTotalDegreeLeSub : ∀ Q : MvPolynomial (Fin s) (WittVector p K), Q.totalDegree ≤ g →
      eval₂ c a Q ∈ matrixMvPolynomial_41.F ((κ * g : ℕ) : ℤ) := fun Q hQ =>
    (evalMembership_4 c matrixMvPolynomial_41 κ 0 g a 0 Q
      hMonicIdentity_2 hc₀ (fun o => ⟨ha₀ o, by simp⟩) hQ).1
  obtain ⟨tt, httImpl⟩ : ∃ tt : Fin s → WittVector p S, ∀ o,
      tt o = WittVector.teichmuller p ((eval₂ c a (pderiv o P)).coeff 0) := ⟨_, fun _ => rfl⟩
  have hXDistinct : ∀ o, (pderiv o P).totalDegree ≤ g :=
      fun o => (IsLocalRingIsAdicCompleteCondition.ArithmeticSubmoduleMatrixCondition_3.pderivEqZero o P).trans hP
  have hAddIdentity_45 : ∀ o, AnalyticAtCondition Ψ ((κ * g : ℕ) : ℤ) (j + 1) (tt o) := fun o => by
    rw [httImpl]; exact hWittVectorEqBy_3 _ _ (by simpa using hAddIdentity_36 _ _ (hTotalDegreeLeSub _ (hXDistinct o)) 0 (Nat.zero_le _))
  have hd : ∀ o, eval₂ c a (pderiv o P) - tt o ∈ Ψ₁.F (((κ * g : ℕ) : ℤ) - α) := by
    intro o
    refine shift _ _ (hAddIdentity_36 _ _ (sub_mem (hTotalDegreeLeSub _ (hXDistinct o)) (hWittVector_6 _ _ (hAddIdentity_45 o)))) ?_
    change WittVector.constantCoeff (p := p) (eval₂ c a (pderiv o P) - tt o) = 0
    rw [map_sub, httImpl]
    exact sub_eq_zero.2 rfl
  obtain ⟨iteratedPreimage, hp1, hp2, hp3, hPowEqZeroLe⟩ : ∃ iteratedPreimage : Bool × Option (Fin s) → WittVector p S,
      iteratedPreimage (false, none) = eval₂ c a P ∧
      iteratedPreimage (true, none) = eval₂ c (a + h) P - eval₂ c a P - ∑ o, eval₂ c a (pderiv o P) * h o ∧
      (∀ o, iteratedPreimage (false, some o) = tt o * h o) ∧
      (∀ o, iteratedPreimage (true, some o) = (eval₂ c a (pderiv o P) - tt o) * h o) :=
    ⟨fun x => Option.elim x.2
      (cond x.1 (eval₂ c (a + h) P - eval₂ c a P - ∑ o, eval₂ c a (pderiv o P) * h o)
        (eval₂ c a P))
      (fun o => cond x.1 ((eval₂ c a (pderiv o P) - tt o) * h o) (tt o * h o)),
      rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  have hsum : eval₂ c (a + h) P = ∑ x, iteratedPreimage x := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_option (fun subringIdentityColIdentity => iteratedPreimage (true, subringIdentityColIdentity)),
      Fintype.sum_option (fun subringIdentityColIdentity => iteratedPreimage (false, subringIdentityColIdentity)), hp1, hp2]
    simp only [hp3, hPowEqZeroLe]
    have e1 : ∑ o, eval₂ c a (pderiv o P) * h o =
        ∑ o, tt o * h o + ∑ o, (eval₂ c a (pderiv o P) - tt o) * h o := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun o _ => by ring
    linear_combination e1
  have hGBound_3 : (((κ * g : ℕ) : ℤ)) = (κ * g : ℤ) := by push_cast; ring
  have filterInProof_54 : (0 : ℤ) ≤ β := Int.natCast_nonneg β
  have hα0 : (0 : ℤ) ≤ α := Int.natCast_nonneg α
  have hball : ∀ x ∈ (Finset.univ : Finset (Bool × Option (Fin s))),
      ExplicitBounds.CoeffCondition_6 p Ψ α ((κ * g : ℕ) : ℤ) (j + 1) (iteratedPreimage x) := by
    rintro ⟨_ | _, _ | o⟩ _
    · rw [hp1]; exact (toAffineInProof_6 _ _).1 hPa
    · rw [hp3]
      exact (toAffineInProof_6 _ _).1 (hWittVector_23 (by linarith) (Ψ₁.mul (hWittVector_7 _ _ (hAddIdentity_45 o)) (hh₁ o)))
    · rw [hp2]; exact (toAffineInProof_6 _ _).1 (hWittVector_23 (by linarith) hrem)
    · rw [hPowEqZeroLe]; exact (toAffineInProof_6 _ _).1 (hWittVector_23 (by linarith) (Ψ₁.mul (hd o) (hh₁ o)))
  have hcar := CoeffCondition_6.coeffMembership_4 monotoneInProof_93 Finset.univ iteratedPreimage hball le_rfl
  have subMembership : ∀ (γ : ℤ) w, w ∈ Ψ₁.F γ → γ + α * ((j + 1 : ℕ) : ℤ) ≤ μ →
      w.coeff (j + 1) ∈ Ψ.F (μ * (p : ℤ) ^ (j + 1)) := by
    intro γ w hw hγ
    exact monotoneInProof_93 (mul_le_mul_of_nonneg_right hγ (pow_nonneg hp _)) ((toAffineInProof_6 γ w).1 hw (j + 1) le_rfl)
  have hcoefImpl : ∀ x, (iteratedPreimage x).coeff (j + 1) ∈ Ψ.F (μ * (p : ℤ) ^ (j + 1)) := by
    rintro ⟨_ | _, _ | o⟩
    · rw [hp1]
      have h0 := hAddIdentity_36 _ _ (hTotalDegreeLeSub P hP) (j + 1) le_rfl
      exact monotoneInProof_93 (mul_le_mul_of_nonneg_right (by rw [hGBound_3]; exact h1) (pow_nonneg hp _)) h0
    · rw [hp3, httImpl, WittVectorDegrees.wittVectorEqCoeff, hh]
      simp [hbz o (j + 1) (by omega)]
    · rw [hp2]; exact subMembership _ _ hrem (by push_cast at h3 ⊢; linarith)
    · rw [hPowEqZeroLe]; exact subMembership _ _ (Ψ₁.mul (hd o) (hh₁ o)) (by push_cast at h2 ⊢; linarith)
  have hle : (((κ * g : ℕ) : ℤ) - α + α * ((j + 1 : ℕ) : ℤ)) * (p : ℤ) ^ (j + 1) ≤
      μ * (p : ℤ) ^ (j + 1) :=
    mul_le_mul_of_nonneg_right (by push_cast at h2 ⊢; linarith) (pow_nonneg hp _)
  have hIteratedPreimageMembership : (∑ x, iteratedPreimage x).coeff (j + 1) - ∑ x, (iteratedPreimage x).coeff (j + 1) +
      ∑ x, (iteratedPreimage x).coeff (j + 1) ∈ Ψ.F (μ * (p : ℤ) ^ (j + 1)) :=
    add_mem (monotoneInProof_93 hle hcar) (sum_mem fun x _ => hcoefImpl x)
  rw [sub_add_cancel] at hIteratedPreimageMembership
  rw [show b = a + h from funext hSubsemiringDepEqAdd, hsum]
  exact hIteratedPreimageMembership

omit [CharP K p] [IsScalarTower K (MvPolynomial (Fin s) K) F] in
theorem powMembership_6 (f : Fin s → MvPolynomial (Fin s) (WittVector p K)) (g : ℕ)
    (hf : ∀ i, (f i).totalDegree ≤ g) (m : ℕ) [CharP (SharpInequalityReduction.mvPolynomialInProof_51 F s m) p] (Ψ : MulCompatibleAddSubgroups
        (SharpInequalityReduction.mvPolynomialInProof_51 F s m))
    (monotoneInProof_93 : Monotone Ψ.F) (hc : ∀ r : K, algebraMap K (SharpInequalityReduction.mvPolynomialInProof_51 F s m) r ∈ Ψ.F 0) (κ α
        β τ : ℕ)
    (h0 : ∀ l, C (algebraMap _ F (X l : MvPolynomial (Fin s) K)) ∈ Ψ.F κ)
    (hM : ∀ k i l, C (algebraMapDet p f k i l) ∈ Ψ.F (τ * (p : ℤ) ^ (k + 1)))
    (hY : ∀ k l, k < m → mvPolynomialInProof_74 m k l ∈ Ψ.F ((α * (k + 1) - β - τ : ℤ) * (p : ℤ) ^ (k + 1)))
    (hα : κ * g + β + τ ≤ α) (hβ : κ * g + τ ≤ β) :
    ∀ k < m, ∀ i, arithmeticInProof_85 p f m k i ∈ Ψ.F ((α * (k + 1) - β : ℤ) * (p : ℤ) ^ (k + 1)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk i
  have hIsIntegral : (κ * g + β + τ : ℤ) ≤ α := by exact_mod_cast hα
  have hIsIntegralEqBy : (κ * g + τ : ℤ) ≤ β := by exact_mod_cast hβ
  have hk0Impl : (0 : ℤ) ≤ k := Int.natCast_nonneg k
  have hα0 : (0 : ℤ) ≤ α := Int.natCast_nonneg α
  rw [unfoldStepIdentity, mvPolynomialEval_17]
  have hsplit : ((α * (k + 1) - β : ℤ)) * (p : ℤ) ^ (k + 1) =
      (τ : ℤ) * (p : ℤ) ^ (k + 1) + (α * (k + 1) - β - τ : ℤ) * (p : ℤ) ^ (k + 1) := by ring
  rw [hsplit]
  refine sum_mem fun l _ => Ψ.mul (hM k i l) (sub_mem (hY k l hk) ?_)
  refine evalMemPow_2 p Ψ monotoneInProof_93 hc κ α β g (f l) (hf l) _ k ?_ ?_ ?_ _ ?_ ?_ ?_
  · intro l'
    rw [IsLocalRingIsAdicCompleteCondition.ArithmeticSubmoduleMatrixCondition_3.subsemiringDepEqCoeff, ite_eq_left_of_eq_true _ _ (eq_true (Nat.zero_le k))]
    exact h0 l'
  · intro l' n hn1 hnk
    rw [IsLocalRingIsAdicCompleteCondition.ArithmeticSubmoduleMatrixCondition_3.subsemiringDepEqCoeff, ite_eq_left_of_eq_true _ _ (eq_true hnk)]
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hDepthIdentity_2 : n' < m := by omega
    have e : (wittVector_75 (K := K) p m (arithmeticInProof_85 (F := F) p f m) l').coeff (n' + 1) =
        arithmeticInProof_85 (F := F) p f m n' l' := by
      change (if h : n' < m then arithmeticInProof_85 p f m ((⟨n', h⟩ : Fin m) : ℕ) l' else 0) = _
      simp only [hDepthIdentity_2, dite_true]
    rw [e]
    convert ih n' (by omega) hDepthIdentity_2 l' using 2
    push_cast
    ring
  · intro l' n hn
    rw [IsLocalRingIsAdicCompleteCondition.ArithmeticSubmoduleMatrixCondition_3.subsemiringDepEqCoeff, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  · nlinarith
  · linarith
  · linarith

end ExpSymSubmoduleValuationSubringData

section Universal

variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [CharP K p] {s : ℕ}

omit [CharP K p] in
theorem coeffEqAeval_3 {A σ : Type} [CommRing A] [Algebra K A] (x : σ → WittVector p A)
    (P : MvPolynomial σ (WittVector p K)) :
    (SharpInequalityReduction.mvPolynomialWittVector p K x P).coeff 0 =
      aeval (fun l => (x l).coeff 0) (P.map (WittVector.constantCoeff (p := p) (R := K))) := by
  change WittVector.constantCoeff (p := p) (eval₂ (WittVector.map (algebraMap K A)) x P) = _
  rw [eval₂_comp_left, aeval_def, eval₂_map]
  congr 1

omit [CharP K p] in
theorem wittVectorEqSubfield {A B σ : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (ψ : A →ₐ[K] B) (x : σ → WittVector p A) (P : MvPolynomial σ (WittVector p K)) :
    WittVector.map (ψ : A →+* B) (SharpInequalityReduction.mvPolynomialWittVector p K x P) =
      SharpInequalityReduction.mvPolynomialWittVector p K (fun l => WittVector.map (ψ : A →+* B) (x l)) P := by
  change WittVector.map _ (eval₂ _ x P) = eval₂ _ _ P
  rw [eval₂_comp_left]
  congr 1
  refine RingHom.ext fun r => WittVector.ext fun n => ?_
  simp [WittVector.map_coeff]

theorem sumIdentity_205 {L : Type} [Field L] [CharP L p] (n : ℕ) (d : L) (hd : d ≠ 0)
    (A J : Matrix (Fin s) (Fin s) L) (dependsOnInProof_17 : A * J = d • 1) (z : Fin s → L) (i : Fin s) :
    ∑ l, (d⁻¹ * A i l) ^ p ^ n * ∑ l', J l l' ^ p ^ n * z l' = z i := by
  classical
  have key : ∀ l', ∑ l, (d⁻¹ * A i l) ^ p ^ n * J l l' ^ p ^ n = if i = l' then 1 else 0 := by
    intro l'
    have e1 : ∑ l, (d⁻¹ * A i l) ^ p ^ n * J l l' ^ p ^ n =
        (∑ l, d⁻¹ * A i l * J l l') ^ p ^ n := by
      rw [sum_pow_char_pow]
      exact Finset.sum_congr rfl fun l _ => (mul_pow _ _ _).symm
    have e2 : ∑ l, d⁻¹ * A i l * J l l' = d⁻¹ * (A * J) i l' := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [e1, e2, dependsOnInProof_17, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs
    · rw [mul_one, inv_mul_cancel₀ hd, one_pow]
    · rw [mul_zero, mul_zero, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
  calc ∑ l, (d⁻¹ * A i l) ^ p ^ n * ∑ l', J l l' ^ p ^ n * z l'
      = ∑ l', (∑ l, (d⁻¹ * A i l) ^ p ^ n * J l l' ^ p ^ n) * z l' := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = z i := by simp [key]

theorem evalGtCoeff (f : Fin s → MvPolynomial (Fin s) (WittVector p K))
    {F : Type} [Field F] [Algebra (MvPolynomial (Fin s) K) F] [Algebra K F]
    [IsScalarTower K (MvPolynomial (Fin s) K) F]
    {L : Type} [Field L] [Algebra K L] (hMap_301 : F →+* L) (x : Fin s → WittVector p L)
    (mvPolynomialInProof_1026 : ∀ a : MvPolynomial (Fin s) K, hMap_301 (algebraMap _ F a) = aeval (fun l => (x l).coeff 0) a)
    (hΔ : aeval (fun l => (x l).coeff 0) (valuationLtOne_15 p f).det ≠ 0) (m : ℕ) :
    ∀ k < m, ∀ i, eval₂ hMap_301
        (fun v : Fin s × Fin m => (SharpInequalityReduction.mvPolynomialWittVector p K x (f v.1)).coeff (v.2 + 1))
      (arithmeticInProof_85 (F := F) p f m k i) = (x i).coeff (k + 1) := by
  classical
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  set y : Fin s × Fin m → L := fun v => (SharpInequalityReduction.mvPolynomialWittVector p K x (f v.1)).coeff (v.2 + 1) with hy
  set φ : SharpInequalityReduction.mvPolynomialInProof_51 F s m →+* L := eval₂Hom hMap_301 y with hφ
  have hEqInProof_44 : ∀ Q, eval₂ hMap_301 y Q = φ Q := fun Q => rfl
  have hPolynomialEqEval : ∀ r, φ (C r) = hMap_301 r := fun r => eval₂_C _ _ _
  have hMvPolynomialEqMkQ : ∀ v, φ (X v) = y v := fun v => eval₂_X _ _ _
  have hOneIdentity_17 : ∀ r : K, hMap_301 (algebraMap K F r) = algebraMap K L r := by
    intro r
    rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin s) K) F, mvPolynomialInProof_1026,
      MvPolynomial.algebraMap_eq, aeval_C]
  have hmapImpl : ∀ w : WittVector p K, WittVector.map φ (coeffEqSupport p K (SharpInequalityReduction.mvPolynomialInProof_51 F s m) w) =
      coeffEqSupport p K L w := by
    intro w
    refine WittVector.ext fun n => ?_
    rw [coeffEqSupport, coeffEqSupport, WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff,
      MvPolynomial.algebraMap_apply, hPolynomialEqEval, hOneIdentity_17]
  set castAddEqEval : MvPolynomial (Fin s) K →+* L := (aeval fun l => (x l).coeff 0).toRingHom with finsuppSingle_54
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk i
  rw [hEqInProof_44]
  have hagreeImpl : ∀ l', subsemiringDep.algebraicIndependentEqZero k (x l') =
      WittVector.map φ (subsemiringDep.algebraicIndependentEqZero k (wittVector_75 (K := K) p m (arithmeticInProof_85 (F := F) p f m) l')) := by
    intro l'
    refine WittVector.ext fun n => ?_
    rw [WittVector.map_coeff, IsLocalRingIsAdicCompleteCondition.ArithmeticSubmoduleMatrixCondition_3.subsemiringDepEqCoeff, IsLocalRingIsAdicCompleteCondition.ArithmeticSubmoduleMatrixCondition_3.subsemiringDepEqCoeff]
    split_ifs with hn
    · rcases n with _ | n
      · change (x l').coeff 0 = φ (C (algebraMap _ F (X l' : MvPolynomial (Fin s) K)))
        rw [hPolynomialEqEval, mvPolynomialInProof_1026, aeval_X]
      · have hnm : n < m := by omega
        change (x l').coeff (n + 1) = φ (if h : n < m then arithmeticInProof_85 (F := F) p f m n l' else 0)
        simp only [hnm, ↓reduceDIte]
        rw [← hEqInProof_44, ih n (by omega) hnm l']
    · rw [map_zero]
  have hL := evalIdentity_139 p (coeffEqSupport p K L) x
  have hrestImpl : ∀ l, φ ((eval₂ (coeffEqSupport p K (SharpInequalityReduction.mvPolynomialInProof_51 F s m))
      (fun l' => subsemiringDep.algebraicIndependentEqZero k (wittVector_75 (K := K) p m (arithmeticInProof_85 (F := F) p f m) l')) (f l)).coeff (k + 1)) =
      (eval₂ (coeffEqSupport p K L) (fun l' => subsemiringDep.algebraicIndependentEqZero k (x l')) (f l)).coeff (k + 1) := by
    intro l
    rw [← WittVector.map_coeff, eval₂_comp_left]
    congr 2
    · exact RingHom.ext hmapImpl
    · funext l'
      exact (hagreeImpl l').symm
  have hJImpl : ∀ l l', (eval₂ (coeffEqSupport p K L) x (pderiv l' (f l))).coeff 0 = castAddEqEval (valuationLtOne_15 p f l l') :=
    fun l l' => coeffEqAeval_3 p x _
  have uniformPoints_2 : ∀ l, y (l, ⟨k, hk⟩) -
      (eval₂ (coeffEqSupport p K L) (fun l' => subsemiringDep.algebraicIndependentEqZero k (x l')) (f l)).coeff (k + 1) =
      ∑ l', castAddEqEval (valuationLtOne_15 p f l l') ^ p ^ (k + 1) * (x l').coeff (k + 1) := by
    intro l
    have h := hL (f l) k
    simp only [hJImpl] at h
    change (eval₂ (coeffEqSupport p K L) x (f l)).coeff (k + 1) - _ = _
    rw [h]
    ring
  have dependsOnInProof_17 : ((valuationLtOne_15 p f).adjugate.map castAddEqEval) * ((valuationLtOne_15 p f).map castAddEqEval) = castAddEqEval (valuationLtOne_15 p f).det • 1 := by
    have h := congrArg (RingHom.mapMatrix castAddEqEval) (Matrix.adjugate_mul (valuationLtOne_15 p f))
    rw [map_mul] at h
    refine h.trans ?_
    ext a b
    by_cases hab : a = b <;> simp [hab]
  rw [unfoldStepIdentity, mvPolynomialEval_17, map_sum]
  have htermImpl : ∀ l, φ (C (algebraMapDet p f k i l) * (mvPolynomialInProof_74 m k l -
      (eval₂ (coeffEqSupport p K (SharpInequalityReduction.mvPolynomialInProof_51 F s m))
        (fun l' => subsemiringDep.algebraicIndependentEqZero k (wittVector_75 (K := K) p m (arithmeticInProof_85 (F := F) p f m) l'))
        (f l)).coeff (k + 1))) =
      ((castAddEqEval (valuationLtOne_15 p f).det)⁻¹ * ((valuationLtOne_15 p f).adjugate.map castAddEqEval) i l) ^ p ^ (k + 1) *
        ∑ l', ((valuationLtOne_15 p f).map castAddEqEval) l l' ^ p ^ (k + 1) * (x l').coeff (k + 1) := by
    intro l
    rw [map_mul, map_sub, hrestImpl, hPolynomialEqEval, mvPolynomialInProof_74]
    simp only [hk, ↓reduceDIte]
    rw [hMvPolynomialEqMkQ, uniformPoints_2, algebraMapDet, map_pow, map_mul, map_inv₀, mvPolynomialInProof_1026, mvPolynomialInProof_1026]
    rfl
  simp only [htermImpl]
  exact sumIdentity_205 p (k + 1) _ hΔ _ _ dependsOnInProof_17 _ i

def specCommRingCat (s : ℕ) : Fin s → WittVector p (MvPolynomial (Fin s × ℕ) K) :=
  fun l => WittVector.mk p fun n => X (l, n)

theorem letIInProof_6 (f : Fin s → MvPolynomial (Fin s) (WittVector p K))
    (hΔ : (valuationLtOne_15 p f).det ≠ 0) (m : ℕ) (k : ℕ) (hk : k < m) (i : Fin s) :
    letI U := MvPolynomial (Fin s × ℕ) K
    letI F := FractionRing (MvPolynomial (Fin s) K)
    letI L := FractionRing U
    letI ι₀ : MvPolynomial (Fin s) K →+* L :=
      (algebraMap U L).comp (rename fun l : Fin s => (l, 0)).toRingHom
    ∃ hι : Function.Injective ι₀,
      eval₂ (IsFractionRing.lift hι) (fun v : Fin s × Fin m =>
          algebraMap U L ((SharpInequalityReduction.mvPolynomialWittVector p K (specCommRingCat p s) (f v.1)).coeff (v.2 + 1)))
        (arithmeticInProof_85 (F := F) p f m k i) = algebraMap U L (X (i, k + 1)) := by
  classical
  have hAevalIdentity_4 : Function.Injective (rename fun l : Fin s => ((l, 0) : Fin s × ℕ) :
      MvPolynomial (Fin s) K →ₐ[K] MvPolynomial (Fin s × ℕ) K) :=
    rename_injective _ fun a b h => by simpa using congrArg Prod.fst h
  have hι : Function.Injective ((algebraMap (MvPolynomial (Fin s × ℕ) K)
      (FractionRing (MvPolynomial (Fin s × ℕ) K))).comp
      (rename fun l : Fin s => ((l, 0) : Fin s × ℕ)).toRingHom) :=
    (IsFractionRing.injective _ _).comp hAevalIdentity_4
  refine ⟨hι, ?_⟩
  set U := MvPolynomial (Fin s × ℕ) K
  set L := FractionRing U
  let periodPairWeierstrassP_2 : Fin s → WittVector p L := fun l => WittVector.map (algebraMap U L) (specCommRingCat p s l)
  have hx0 : ∀ l, (periodPairWeierstrassP_2 l).coeff 0 = algebraMap U L (X (l, 0)) := fun l => by
    simp [periodPairWeierstrassP_2, specCommRingCat, WittVector.map_coeff]
  have logHeightLeFinrank : ∀ a : MvPolynomial (Fin s) K, aeval (fun l => (periodPairWeierstrassP_2 l).coeff 0) a =
      algebraMap U L (rename (fun l : Fin s => ((l, 0) : Fin s × ℕ)) a) := by
    intro a
    induction a using MvPolynomial.induction_on with
    | C r => rw [aeval_C, rename_C, IsScalarTower.algebraMap_apply K U L]; rfl
    | add a b ha hb => simp [ha, hb]
    | mul_X a l ha =>
      simp only [map_mul, aeval_X, rename_X]
      rw [ha, hx0]
  have mvPolynomialInProof_1026 : ∀ a : MvPolynomial (Fin s) K,
      IsFractionRing.lift hι (algebraMap _ (FractionRing (MvPolynomial (Fin s) K)) a) =
      aeval (fun l => (periodPairWeierstrassP_2 l).coeff 0) a := by
    intro a
    rw [IsFractionRing.lift_algebraMap, logHeightLeFinrank]
    rfl
  have hValueNeZero_15 : aeval (fun l => (periodPairWeierstrassP_2 l).coeff 0) (valuationLtOne_15 p f).det ≠ 0 := by
    rw [← mvPolynomialInProof_1026]
    exact fun h => hΔ ((injective_iff_map_eq_zero
      (algebraMap _ (FractionRing (MvPolynomial (Fin s) K)))).1
      (IsFractionRing.injective _ _) _ ((map_eq_zero _).1 h))
  have hy : (fun v : Fin s × Fin m =>
      algebraMap U L ((SharpInequalityReduction.mvPolynomialWittVector p K (specCommRingCat p s) (f v.1)).coeff (v.2 + 1)))
      = fun v => (SharpInequalityReduction.mvPolynomialWittVector p K periodPairWeierstrassP_2 (f v.1)).coeff (v.2 + 1) := by
    funext v
    change _ = (SharpInequalityReduction.mvPolynomialWittVector p K
        (fun l => WittVector.map ((IsScalarTower.toAlgHom K U L : U →ₐ[K] L) :
      U →+* L) (specCommRingCat p s l)) (f v.1)).coeff _
    rw [← wittVectorEqSubfield, WittVector.map_coeff]
    rfl
  rw [hy, evalGtCoeff p f _ periodPairWeierstrassP_2 mvPolynomialInProof_1026 hValueNeZero_15 m k hk i]
  change (WittVector.map (algebraMap U L) (specCommRingCat p s i)).coeff (k + 1) = _
  rw [WittVector.map_coeff]
  rfl

end Universal

end ExplicitBounds.NumberFieldAbc.GrowthSteps.AdjugateFilterNeTheory
