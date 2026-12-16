import P.TranscendenceValuations.ProjectiveEndomorphisms.PullBind
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EffectiveElimination.C
open MvPolynomial Module Matrix ProjectiveDynamics.CurveOrbitUltraproduct
open FunctionFieldHeights (AlgebraicClosureCarrier addSubmonoidInProof SubfieldWittVectorCondition)
open ValuationHeightToolkit (affineHeightImpl)
noncomputable section
variable {f : subringInProof_17 2} {R n J m : ℕ} {ι : Fin 3 → AddSubmonoidSubmoduleCarrier 1} {q : AddSubmonoidSubmoduleCarrier 2} {A : Fin 2 → AddSubmonoidSubmoduleCarrier 2}

theorem leRflLtPowSelf {j k x y : ℕ} (n : ℕ) (h : y ≤ T k x) (hn : j + k + 1 ≤ n := by omega) : T j y ≤ T n x := boxInProof (addBound_16 h) hn le_rfl
theorem maxBound {j k x y : ℕ} (h : T k x ≤ y) : T (j + k) x ≤ T j y :=
  (addIdentity_19 j k _).symm.trans_le (succPowLePowRightLe _ (h.trans (Nat.le_add_right _ _)))
theorem aevalIdentity_5 : IntermediateFieldGeneralType := fun f R c j k => by
  induction k with
  | zero => exact fun _ => ⟨by rw [pow_zero]; rfl, 1, one_ne_zero, fun i => (FunctionFieldHeights.EncPrimrecCondition.ackMembershipEqA _).trans
      (by rw [map_one, one_mul]; exact (bind₁_X_right _ i).symm)⟩
  | succ k ih =>
    intro h
    obtain ⟨d1, a, a0, e⟩ := ih (by omega)
    obtain ⟨d2, -, x, x0, e'⟩ := c.step (j + k) (by omega)
    refine ⟨?_, x * a ^ f.d, mul_ne_zero x0 (pow_ne_zero _ a0), fun i => ?_⟩
    · rw [ProjectiveDynamics.CurveOrbitUltraproduct.comp, FunctionFieldHeights.EncPrimrecCondition.pullDPosEqMul, mul_assoc, ← add_assoc, d2, mul_left_comm, d1]; ring
    · rw [ProjectiveDynamics.CurveOrbitUltraproduct.comp, FunctionFieldHeights.EncPrimrecCondition.pullDPosEqPull, ← add_assoc, e', map_mul, algHom_C, algebraMap_eq, map_mul, mul_assoc, map_pow]
      refine congrArg _ ((bind₁_bind₁ _ _ _).trans (((congrArg (bind₁ · (f.F i)) (funext e)).trans
        (FunctionFieldHeights.mvPolynomialIdentity_14 (f.hom i) (C a) _)).trans (congrArg _ (bind₁_bind₁ _ _ _).symm)))
theorem mulIdentity_858 (f : subringInProof_17 2) (l k : ℕ) : (f.pow l).pow k = f.pow (l * k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ, f.addEqPullDPos, ← ih]; rfl
theorem aevalIdentity_82 (ι : Fin 3 → AddSubmonoidSubmoduleCarrier 1) (t : SubmoduleSubringCarrier 1) (G : AddSubmonoidSubmoduleCarrier 2) : eval (mvPolynomialEqAeval ι t) G = eval t (bind₁ ι G) := (ProjectiveDynamics.evalIdentity_8 _ _ _).symm
theorem rootsIffNatDegree (h : PrImpl m ι q) {G : AddSubmonoidSubmoduleCarrier 2} {e : ℕ} (g : G.IsHomogeneous e) : bind₁ ι G = 0 ↔ q ∣ G := by
  rcases eq_or_ne G 0 with rfl | n
  · simp
  · exact (aevalDistinct_2 AlgebraicClosureCarrier m ι q h).1 G (SubfieldWittVectorCondition.totalDegreeEqM g n).1
theorem isHomogeneousInProof_63 {e : ℕ} (a : MvPolynomialIsHomogeneousCondition e A) (c : Fin 2 → AlgebraicClosureCarrier) : (∑ i, c i • A i).IsHomogeneous e :=
  IsHomogeneous.sum _ _ _ fun i _ => (homogeneousSubmodule _ AlgebraicClosureCarrier e).smul_mem _ (a i)
theorem uniformPoints_18 (h : PrImpl m ι q) {e : ℕ} (a : MvPolynomialIsHomogeneousCondition e A) : matrixInProof_16 0 ι A ↔ PrimeCondition_16 A q := by
  have k : ∀ c : Fin 2 → AlgebraicClosureCarrier, bind₁ ι (∑ i, c i • A i) = ∑ i, C (c i) * bind₁ ι (A i) := fun c => by
    simp only [map_sum, smul_eq_C_mul, map_mul, bind₁_C_right]
  refine ⟨fun ⟨k', x, mvPolynomialInProof, x0, x1, x2Impl⟩ => ?_, fun ⟨c, c0, d⟩ => ⟨0, fun i => C (c i), le_rfl, fun z => c0 (funext fun i =>
    C_eq_zero.1 (congrFun z i)), fun i => isHomogeneous_C _ _, (k c).symm.trans ((rootsIffNatDegree h (isHomogeneousInProof_63 a c)).2 d)⟩⟩
  have e : ∀ i, x i = C ((x i).coeff 0) := fun i =>
    totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 ((x1 i).totalDegree_le.trans mvPolynomialInProof))
  exact ⟨fun i => (x i).coeff 0, fun z => x0 (funext fun i => (e i).trans (C_eq_zero.2 (congrFun z i))),
    (rootsIffNatDegree h (isHomogeneousInProof_63 a _)).1 ((k _).trans (by simpa only [← e] using x2Impl))⟩
theorem totalDegreeEqM_2 (h : PrImpl m ι q) : q.totalDegree = m := h.hom.2.totalDegree h.prime.ne_zero
theorem matrixInProof_16.le (h : PrImpl m ι q) {e : ℕ} (a : MvPolynomialIsHomogeneousCondition e A) (i : LinearIndependent AlgebraicClosureCarrier A) (d : matrixInProof_16 0 ι A) : m ≤ e :=
  let ⟨c, c0, d⟩ := (uniformPoints_18 h a).1 d
  ((totalDegreeEqM_2 h).ge.trans (totalDegree_le_of_dvd_of_isDomain d fun z => c0 (funext (Fintype.linearIndependent_iff.1 i c z)))).trans
    (isHomogeneousInProof_63 a c).totalDegree_le
theorem HasDerivAtCondition.infinitePlaceLeLogHeight (c : HasDerivAtCondition f R) {S : Finset ℕ} {G : AddSubmonoidSubmoduleCarrier 2} (g : G ≠ 0) (h : ∀ j ∈ S, j ≤ R ∧ c.q j ∣ G) :
    ∑ j ∈ S, c.m j ≤ G.totalDegree := by
  have d := Finset.prod_dvd_of_isRelPrime (t := S) (s := c.q) (fun i a j b e => (c.pr i).prime.irreducible.isRelPrime_iff_not_dvd.2
    fun x => e (c.ne i (h i a).1 j (h j b).1 x)) fun j a => (h j a).2
  exact ((IsHomogeneous.prod S c.q c.m fun j _ => (c.pr j).hom.2).totalDegree
    (Finset.prod_ne_zero_iff.2 fun j _ => (c.pr j).prime.ne_zero)).ge.trans (totalDegree_le_of_dvd_of_isDomain d g)
theorem HasDerivAtCondition.cardLeMul_8 (c : HasDerivAtCondition f R) (S : Finset ℕ) : S.card ≤ ∑ j ∈ S, c.m j :=
  (Finset.card_eq_sum_ones S).trans_le (Finset.sum_le_sum fun j _ => (c.pr j).aIdentity)
theorem HasDerivAtCondition.equivLeCard (c : HasDerivAtCondition f R) {S : Finset ℕ} {G : AddSubmonoidSubmoduleCarrier 2} (g : G ≠ 0) (h : ∀ j ∈ S, j ≤ R) (l : G.totalDegree < S.card) :
    ∃ j ∈ S, ¬ c.q j ∣ G := by
  by_contra! k
  exact l.not_ge ((c.cardLeMul_8 S).trans (c.infinitePlaceLeLogHeight g fun j a => ⟨h j a, k j a⟩))
theorem subringMvPolynomial_2.valuePos_26 (c : subringMvPolynomial_2 f n J) : 0 < c.D := (c.pr 0).aIdentity.trans_le (c.le 0 (Nat.zero_le _))
theorem subringMvPolynomial_2.subMembership (c : subringMvPolynomial_2 f n J) {x : ℕ} (h : f.d ^ x ≤ n) : x ≤ J := (Nat.pow_le_pow_iff_right c.smImpl.1).1
  (h.trans ((Nat.le_mul_of_pos_right _ (Nat.pow_pos c.valuePos_26)).trans c.factorialBound))
theorem subringMvPolynomial_2.xLeJ (c : subringMvPolynomial_2 f n J) {x k y : ℕ} (h : x ≤ T k y) (d : f.d ≤ T k y) (l : T (k + 2) y ≤ n) : x ≤ J :=
  c.subMembership ((cMFieldProperties 2 k ((Le.subInProof_2 d).pow (Le.subInProof_2 h))).trans l)
theorem evalEqZero_97 (f : subringInProof_17 2) {k : ℕ} {y : SubmoduleSubringCarrier 2} (h : eval y (f.pow k).arithmeticEqMvPolynomial = 0) : ∃ s, eval (f.eNNRealIdentity^[s] y) f.arithmeticEqMvPolynomial = 0 := by
  rw [f.rangeIdentity_150, map_prod, Finset.prod_eq_zero_iff] at h
  obtain ⟨s, -, h⟩ := h
  exact ⟨s, f.powIdentity_22 s y ▸ ((f.pow s).aevalIdentity_22 y _).symm.trans h⟩

end
end EffectiveElimination.C
