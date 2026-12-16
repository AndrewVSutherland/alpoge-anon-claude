import P.TranscendenceValuations.CurveOrbitPoints.Split2
import P.TranscendenceValuations.CurveOrbitPoints.SubalgebraBind
import P.TranscendenceValuations.CurveOrbitPoints.AlgebraMapEqFinrankIdentity
import P.TranscendenceValuations.CurveOrbitPoints.TransitionMap2
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ProjectiveDynamics.CurveOrbitUltraproduct.U
open MvPolynomial Matrix
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open FunctionFieldHeights (AlgebraicClosureCarrier addSubmonoidInProof SubfieldWittVectorCondition)
open ProjectiveDynamics.FramePlaceDimDimData (subalgebraInProof IsAlgebraicSubfieldCondition MvPolynomialAevalCondition)
open scoped Classical
variable {δ : ℕ} (S : SequenceOfBlowups_2 δ) {f : FunctionFieldHeights.EncPrimrecCondition S.AlgebraicClosureMvPolynomialCarrier 2}
def padicIntIffValuation (n : ℕ) (j : ℤ) : ℕ := (S.d n).C.e (S.subMembership n j)
def matrixDep_2 (n : ℕ) (j : ℤ) : ProjectiveDynamics.EncPrimrecCondition AlgebraicClosureCarrier 1 (padicIntIffValuation S n j) := ((S.d n).C.φ (S.subMembership n j)).map (S.d n).σ
theorem polynomialIdentity_2 (hf : S.SubMembershipInlIdentityCondition f) (j : ℤ) : ∀ᶠ n in filterInProof_6, 0 < padicIntIffValuation S n j ∧ padicIntIffValuation S n j ≤ δ ^ 2 ∧ padicIntIffValuation S n j * S.m n (j + 1) = δ * S.m n j ∧
    ∃ c : AlgebraicClosureCarrier, c ≠ 0 ∧ ∀ i, bind₁ (matrixDep_2 S n j).F (S.ι n (j + 1) i) = C c * bind₁ (S.ι n j) (S.comapIffValuation_2 n (f.F i)) := by
  filter_upwards [S.subMembershipIdentity_8 j 1, hf.2] with n ⟨_, l1, l2Impl⟩ b
  rw [Nat.cast_one] at l1
  obtain ⟨s1, s2, -, c, s3Impl⟩ := (S.d n).C.step (S.subMembership n j) (by omega)
  rw [← l1] at s1 s3Impl
  have e0 : 0 < padicIntIffValuation S n j := Nat.pos_of_ne_zero fun z => (Nat.mul_pos (two_pos.trans_le S.two) (S.degreeOfEqMinpoly n j).aIdentity).ne'
    (s1.symm.trans (mul_eq_zero_of_left z _))
  have k : ∀ i, bind₁ (matrixDep_2 S n j).F (S.ι n (j + 1) i) = C ((S.d n).σ c) * bind₁ (S.ι n j) (S.comapIffValuation_2 n (f.F i)) := fun i => by
    have := congrArg (map (S.d n).σ) (s3Impl i)
    rw [map_mul, map_bind₁, map_bind₁, map_C, ← b] at this
    exact this
  refine ⟨e0, s2, s1, _, fun z => one_ne_zero ((S.degreeOfEqMinpoly n (j + 1)).nz 1 fun i => ?_), k⟩
  rw [not_not.1 (mt ((matrixDep_2 S n j).bindNeZero e0) (not_not.2 ((k i).trans (by rw [z, map_zero, zero_mul])))), map_zero]
theorem bindDistinct (hf : S.SubMembershipInlIdentityCondition f) (j : ℤ) {A : addSubmonoidInProof S.AlgebraicClosureMvPolynomialCarrier 2} {d : ℕ} (h : A.IsHomogeneous d) : ∀ᶠ n in filterInProof_6, ∃ c : AlgebraicClosureCarrier, c ≠ 0 ∧
    bind₁ (matrixDep_2 S n j).F (bind₁ (S.ι n (j + 1)) (S.comapIffValuation_2 n A)) = C c * bind₁ (S.ι n j) (S.comapIffValuation_2 n (f.pull A)) := by
  filter_upwards [polynomialIdentity_2 S hf j, S.bindIdentity f.F A] with n ⟨_, _, _, c, c0, e⟩ b
  refine ⟨c ^ d, pow_ne_zero _ c0, ?_⟩
  rw [show S.comapIffValuation_2 n (f.pull A) = _ from b, bind₁_bind₁, bind₁_bind₁, funext e, map_pow]
  exact FunctionFieldHeights.mvPolynomialIdentity_14 (S.isHomogeneousInProof_8 h n) (C c) _
theorem factorialBound (hf : S.SubMembershipInlIdentityCondition f) (u : S.TendstoAtTopCondition_2) (j : ℤ) : ∀ K, ∀ᶠ n in filterInProof_6, K ≤ S.m n j := by
  have := S.two
  induction j using Int.induction_on with
  | zero => exact u.eventually_ge_atTop
  | succ i ih => exact fun K => ((ih (δ * K)).and (polynomialIdentity_2 S hf i)).mono fun n ⟨a, _, b, c, _⟩ =>
      Nat.le_of_mul_le_mul_left (c := δ ^ 2) (by nlinarith [Nat.mul_le_mul_right (S.m n (i + 1)) b]) (by positivity)
  | pred i ih =>
    intro K
    filter_upwards [ih (δ * K), polynomialIdentity_2 S hf (-i - 1)] with n a ⟨b, _, c, _⟩
    rw [sub_add_cancel] at c
    exact Nat.le_of_mul_le_mul_left (c := δ) (a.trans ((Nat.le_mul_of_pos_left _ b).trans_eq c)) (by omega)
theorem valuationLePow_4 (j : ℤ) (a : valuationSubringInProof) : ∀ᶠ n in filterInProof_6, inlIdentity n (S.p j a) = mvPolynomialEqAeval (S.ι n j) (a.at n).rep :=
  (eventually_all.2 fun i => germIdentity_2 fun n => mvPolynomialEqAeval (S.ι n j) (a.at n).rep i).mono fun _ => funext
theorem primrecGtEncode {j : ℤ} {a : valuationSubringInProof} {A : addSubmonoidInProof S.AlgebraicClosureMvPolynomialCarrier 2} :
    aeval (S.p j a) A = 0 ↔ ∀ᶠ n in filterInProof_6, eval (a.at n).rep (bind₁ (S.ι n j) (S.comapIffValuation_2 n A)) = 0 :=
  S.aevalIffEval.trans (eventually_congr ((valuationLePow_4 S j a).mono fun n h => by rw [h, evalIdentity_8]; rfl))
theorem matrixDepIdentity_4 (j : ℤ) (a : valuationSubringInProof) : ∀ᶠ n in filterInProof_6, (S.φ j a).at n = aevalEquivEqMinpoly (matrixDep_2 S n j) (a.at n) := germIdentity_2 _
theorem commRingCatIdentity {j : ℤ} {a b : valuationSubringInProof} : S.φ j a = b ↔ ∀ᶠ n in filterInProof_6, aevalEquivEqMinpoly (matrixDep_2 S n j) (a.at n) = b.at n :=
  filterIff_5.trans (eventually_congr ((matrixDepIdentity_4 S j a).mono fun _ h => Eq.congr_left h))
theorem pderivIdentity_24 (f : FunctionFieldHeights.EncPrimrecCondition S.AlgebraicClosureMvPolynomialCarrier 2) : ∀ᶠ n in filterInProof_6, S.comapIffValuation_2 n f.arithmeticEqMvPolynomial = (of fun i j => pderiv j (S.comapIffValuation_2 n (f.F i))).det := by
  choose P hP using fun i => idealIdentityEqA (map (algebraMap S.AlgebraicClosureMvPolynomialCarrier Q) (f.F i))
  filter_upwards [aevalIdentityEqEvalRingHom (of fun i j => pderiv j (P i)).det, eventually_all.2 fun i => aevalIdentityEqEvalRingHom (P i)] with n a b
  rw [pderivIdentity_4, pderivIdentity_4] at a
  simp only [hP] at a b
  simp only [← b] at a
  exact (congrArg (aevalIdentity_5 n) (pderivIdentity_4 _ f.F)).trans a
theorem existsSubalgebraSubfield (f : FunctionFieldHeights.EncPrimrecCondition S.AlgebraicClosureMvPolynomialCarrier 2) (A B : addSubmonoidInProof S.AlgebraicClosureMvPolynomialCarrier 2) : ∃ s : Finset Q, ∀ u,
    subalgebraInProof (Subfield.closure s) (map (algebraMap S.AlgebraicClosureMvPolynomialCarrier Q) (f.pull^[u] A)) ∧
      subalgebraInProof (Subfield.closure s) (map (algebraMap S.AlgebraicClosureMvPolynomialCarrier Q) (f.pull^[u] B)) := by
  have e : ∀ (s : Finset Q) (P : addSubmonoidInProof Q 2), P.coeffs ⊆ s → subalgebraInProof (Subfield.closure s) P := fun s P h α => by
    by_cases z : P.coeff α = 0
    exacts [z ▸ zero_mem _, Subfield.subset_closure (h (coeff_mem_coeffs α z))]
  refine ⟨(Finset.univ.biUnion fun i => (map (algebraMap S.AlgebraicClosureMvPolynomialCarrier Q) (f.F i)).coeffs) ∪
    ((map (algebraMap S.AlgebraicClosureMvPolynomialCarrier Q) A).coeffs ∪ (map (algebraMap S.AlgebraicClosureMvPolynomialCarrier Q) B).coeffs), fun u => ?_⟩
  induction u with
  | zero => exact ⟨e _ _ (Finset.subset_union_left.trans Finset.subset_union_right),
      e _ _ (Finset.subset_union_right.trans Finset.subset_union_right)⟩
  | succ u ih =>
    simp only [Function.iterate_succ_apply', show ∀ P, f.pull P = bind₁ f.F P from fun _ => rfl, map_bind₁]
    refine ih.imp (subalgebraBind fun i => ?_) (subalgebraBind fun i => ?_) <;> exact e _ _ ((Finset.subset_biUnion_of_mem
      (fun i => (map (algebraMap S.AlgebraicClosureMvPolynomialCarrier Q) (f.F i)).coeffs) (Finset.mem_univ i)).trans Finset.subset_union_left)
theorem bMembership (hf : S.SubMembershipInlIdentityCondition f) (u : S.TendstoAtTopCondition_2) {addSubgroupInProof_2 : ℤ → ℕ → Finset colIdentityMemValuationSubring} {repEqZero : ℤ → ℕ → colIdentityMemValuationSubring → Finset colIdentityMemValuationSubring}
    (ln : ∀ j, ∀ᶠ n in filterInProof_6, addSubgroupInProof (aevalEquivEqMinpoly (matrixDep_2 S n j)) (padicIntIffValuation S n j) (addSubgroupInProof_2 j n) (repEqZero j n))
    (P : ℕ → ℤ → ℕ → colIdentityMemValuationSubring → Prop) (c₀ : ℕ)
    (h0 : ∀ v j, ∀ᶠ n in filterInProof_6, ∃ T : Finset colIdentityMemValuationSubring, T.card ≤ c₀ * S.m n j ∧ ∀ a, P v j n a → a ∈ T)
    (h1 : ∀ v j, ∀ᶠ n in filterInProof_6, ∀ a, P v (j + 1) n (aevalEquivEqMinpoly (matrixDep_2 S n j) a) → P (v + 1) j n a) (j : ℤ) :
    S.N j {a | ∀ᶠ n in filterInProof_6, P 0 j n (a.at n)} := by
  have key : ∀ w v j, ∃ K, ∀ᶠ n in filterInProof_6, ∃ T : Finset colIdentityMemValuationSubring, T.card * δ ^ w ≤ c₀ * S.m n j + K ∧ ∀ a, P v j n a → a ∈ T := by
    intro w
    induction w with
    | zero => exact fun v j => ⟨0, by simpa using h0 v j⟩
    | succ w ih =>
      intro v j
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by ring⟩
      obtain ⟨K, h⟩ := ih (v + 1) i
      refine ⟨K * δ + 2 * δ ^ 2 * δ ^ (w + 1), ?_⟩
      filter_upwards [h, ln i, h1 v i, polynomialIdentity_2 S hf i] with n ⟨T, t1, t2⟩ l p ⟨e0, e1, e2, _⟩
      obtain ⟨T', s1, s2⟩ := l.bMembership T
      refine ⟨T', Nat.le_of_mul_le_mul_left ?_ e0, fun b x => s2 b fun a y => t2 a (p a (y ▸ x))⟩
      generalize padicIntIffValuation S n i = e at e0 e1 e2 s1
      calc _ = e * T'.card * δ ^ (w + 1) := by ring
        _ ≤ (T.card + e * (2 * δ ^ 2)) * δ ^ (w + 1) := by gcongr; exact s1.trans (by gcongr)
        _ = T.card * δ ^ w * δ + e * (2 * δ ^ 2 * δ ^ (w + 1)) := by ring
        _ ≤ (c₀ * S.m n i + e * K) * δ + e * (2 * δ ^ 2 * δ ^ (w + 1)) := by
          gcongr; exact t1.trans (by gcongr; exact Nat.le_mul_of_pos_left _ e0)
        _ = c₀ * (δ * S.m n i) + e * (K * δ + 2 * δ ^ 2 * δ ^ (w + 1)) := by ring
        _ = _ := by rw [← e2]; ring
  intro c
  obtain ⟨K, h⟩ := key (c * (c₀ + 1)) 0 j
  obtain ⟨T, h⟩ := h.choice
  refine ⟨T, (h.and (factorialBound S hf u j K)).mono fun n ⟨a, b⟩ => Nat.le_of_mul_le_mul_left (c := c₀ + 1) ?_ c₀.succ_pos,
    fun a x => (h.and x).mono fun n y => y.1.2 _ y.2⟩
  nlinarith [a.1, Nat.mul_le_mul_left (T n).card (Nat.lt_pow_self (n := c * (c₀ + 1)) S.two).le]

end ProjectiveDynamics.CurveOrbitUltraproduct.U
