import P.TranscendenceValuations.CurveOrbitPoints.IffIsUnitIffTotalDegreeOfIsReduced
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ProjectiveDynamics.CurveOrbitUltraproduct
open MvPolynomial Filter FunctionFieldHeights Matrix submonoidCondition
open ProjectiveDynamics.FramePlaceDimDimData (subalgebraInProof IsAlgebraicSubfieldCondition MvPolynomialAevalCondition)
noncomputable section
variable {κ : Type} [Field κ]

theorem submonoidCondition.valuePos_22 {m : ℕ} {ι : Fin 3 → addSubmonoidInProof κ 1} {q : addSubmonoidInProof κ 2} (h : PrImpl m ι q) : 0 < m := Nat.pos_of_ne_zero fun e =>
  h.prime.not_unit (valuationIffCoeff.2 ⟨h.prime.ne_zero, (h.hom.2.totalDegree h.prime.ne_zero).trans e⟩)
theorem submonoidCondition.mulBoundInProof_328 {f : EncPrimrecCondition κ 2} {b m ι q} {φ : ℕ → EncPrimrecCondition κ 1} (h : AddSubmonoidStepPullPullData f b m ι q φ) (j : ℕ) : (φ j).d ≤ b * f.d := by
  obtain ⟨c, hc⟩ := h.step j
  have p := (h.pr (j + 1)).2
  obtain ⟨i, hi⟩ : ∃ i, (φ j).pull (ι (j + 1) i) ≠ 0 := by
    by_contra! n
    refine one_ne_zero ((φ j).hYEqZero 1 (congrFun (p.nz (fun l => eval 1 ((φ j).F l)) fun i => ?_)))
    rw [← evalIdentity_8]
    exact (congrArg (eval 1) (n i)).trans (map_zero _)
  have h1 : ((φ j).pull (ι (j + 1) i)).IsHomogeneous ((φ j).d * m (j + 1)) := (p.hom.1 i).aeval _ (φ j).hom
  have h2 : ((φ j).pull (ι (j + 1) i)).IsHomogeneous (m j * f.d) := by
    rw [hc]; exact (((f.hom i).map _).aeval _ (h.pr j).2.hom.1).C_mul _
  exact ((Nat.le_mul_of_pos_right _ (valuePos_22 p)).trans_eq (h1.inj_right h2 hi)).trans (Nat.mul_le_mul_right _ (h.pr j).1)
theorem submonoidCondition.subfieldGt_7 {φ : ℕ → EncPrimrecCondition κ 1} {b : ℕ} (h : ∀ n, (φ n).d ≤ b) :
    ∃ φ' : EncPrimrecCondition (submoduleInProof_103 κ) 1, ∀ i, subfieldInProof_3 (fun n => (φ n).F i) (φ'.F i) := by
  obtain ⟨d, -, hd⟩ := constEqC (.of_forall h)
  choose F a using fun i => existsLimSig (.of_forall fun n => ((φ n).hom i).totalDegree_le.trans (h n))
  exact ⟨⟨F, d, let ⟨n, e⟩ := hd.exists; e ▸ (φ n).d_pos, fun i => ((a i).hom d).2 (hd.mono fun n e => e ▸ (φ n).hom i),
    (tEqZero_6 a).2 (.of_forall fun n => (φ n).hYEqZero)⟩, a⟩
def submonoidCondition.filterEqOne (kt : Subfield κ) : Subfield (submoduleInProof_103 κ) :=
  { (π.comp (kt.subtype.compLeft ℕ)).range with
    inv_mem' := by
      rintro _ ⟨s, rfl⟩
      exact ⟨s⁻¹, Germ.coe_inv (fun n => (s n : κ))⟩ }
theorem submonoidCondition.monoFilterIffMem {kt : Subfield κ} {s : ℕ → κ} (h : ∀ᶠ n in filterInProof_11, s n ∈ kt) : π s ∈ filterEqOne kt := by
  obtain ⟨r, hr⟩ := (h.mono fun n e => (⟨⟨s n, e⟩, rfl⟩ : ∃ r : kt, (r : κ) = s n)).choice
  exact ⟨r, filterIff_12.2 hr⟩
theorem submonoidCondition.surjectivePolynomial_2 {kt : Subfield κ} (h : IsAlgebraicSubfieldCondition kt) : IsAlgebraicSubfieldCondition (filterEqOne kt) := by
  rintro c ⟨p, p0, p1⟩
  obtain ⟨s, rfl⟩ := surjectiveInProof_20 c
  obtain ⟨P, hP⟩ := (Polynomial.mem_lifts _).1 ((Polynomial.lifts_iff_coeff_lifts (f := π.comp (kt.subtype.compLeft ℕ))
    (p.map (algebraMap _ (submoduleInProof_103 κ)))).2 fun i => by rw [Polynomial.coeff_map]; exact (p.coeff i).2)
  have a : π (kt.subtype.compLeft ℕ (P.coeff p.natDegree)) ≠ 0 := fun e => Polynomial.leadingCoeff_ne_zero.2 p0 (Subtype.ext (by
    have := congrArg (fun r : Polynomial (submoduleInProof_103 κ) => r.coeff p.natDegree) hP
    simp only [Polynomial.coeff_map] at this
    exact this.symm.trans e))
  have b : π (P.eval₂ (kt.subtype.compLeft ℕ) s) = 0 := by
    rw [Polynomial.hom_eval₂, ← Polynomial.eval_map, hP, Polynomial.eval_map_algebraMap, p1]
  refine monoFilterIffMem (((filterIff_10.1 a).and (filterIff_13.1 b)).mono fun n e => h _ ⟨P.map (ev kt n), fun z => e.1 ?_, ?_⟩)
  · have := congrArg (fun r : Polynomial kt => ((r.coeff p.natDegree : kt) : κ)) z
    simp only [Polynomial.coeff_map] at this
    exact this
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact (Polynomial.hom_eval₂ P _ (ev κ n) s).symm.trans e.2
theorem submonoidCondition.wittVectorIdentity (ι : Fin 3 → addSubmonoidInProof κ 1) (t : Fin 2 → κ) : mvPolynomialEqAeval ι t = fun i => eval t (ι i) := by
  funext i
  rw [mvPolynomialEqAeval, aeval_eq_eval]
theorem submonoidCondition.qDvdG_2 [IsAlgClosed κ] [CharZero κ] (aevalDistinct_2 : SpanAdjoinCondition) {f : EncPrimrecCondition κ 2} {m} {ι : Fin 3 → addSubmonoidInProof κ 1} {q} {Y : Set (ContainsSpecialLinearCardCondition_6 → κ)}
    (p : PrImpl m ι q) (y1Impl : ∀ z ∈ Y, z ∘ .inl = mvPolynomialEqAeval ι (z ∘ .inr)) (y2 : ∀ G : addSubmonoidInProof κ 1, SubfieldWittVectorCondition G → ∃ z ∈ Y, eval (z ∘ .inr) G ≠ 0)
    (fx : NumberFieldSubringCondition f Y) {l : ℕ} {ψ : EncPrimrecCondition κ 1} {R : Finset (MvPolynomial ContainsSpecialLinearCardCondition_6 κ)} {M : Matrix (Fin 2) (Fin 2) κ}
    (hc : EvalDistinctExpSymCondition f l ψ R) (hM : M.det ≠ 0) (h : ∀ t, AevalMatrixCondition R (mvPolynomialEqAeval ι t) (M *ᵥ t)) {P : MvPolynomial ContainsSpecialLinearCardCondition_6 κ} (hP : P ∈ R)
    {G : addSubmonoidInProof κ 2} (g1 : SubfieldWittVectorCondition G) {s : Fin 2 → κ} (g2 : ∀ y, eval y G = eval (Sum.elim y s) P) : q ∣ G := by
  obtain ⟨A, hA, eA⟩ : ∃ A : Fin 2 → MvPolynomial ContainsSpecialLinearCardCondition_6 κ, (∀ i, IsWeightedHomogeneousElimCondition_2 (A i) (0, 1)) ∧
      ∀ (z : ContainsSpecialLinearCardCondition_6 → κ) i, eval z (A i) = (M *ᵥ (z ∘ .inr)) i := by
    refine ⟨fun i => ∑ k : Fin 2, C (M i k) * X (.inr k), fun i => ?_, fun z i => by simp [mulVec, dotProduct]⟩
    refine IsWeightedHomogeneous.sum _ _ _ fun k _ => IsWeightedHomogeneous.C_mul ?_ _
    exact isWeightedHomogeneous_X κ _ (Sum.inr k : ContainsSpecialLinearCardCondition_6)
  have h3 : ∀ z ∈ Y, AevalMatrixCondition R (z ∘ .inl) fun i => eval z (A i) := fun z hz => by
    rw [show (fun i => eval z (A i)) = M *ᵥ (z ∘ .inr) from funext (eA z), y1Impl z hz]
    exact h _
  rcases fx l ψ R A (0, 1) hc hA h3 with a | ⟨c, c0, a⟩
  · refine ((aevalDistinct_2 κ m ι q p).1 G g1).1 (by_contra fun ne => ?_)
    have hh : (bind₁ ι G).IsHomogeneous (m * G.totalDegree) := g1.2.aeval ι p.hom.1
    obtain ⟨z, hz, u⟩ := y2 _ (SubfieldWittVectorCondition.totalDegreeEqM hh ne).1
    have w := a z hz s P hP
    rw [y1Impl z hz, wittVectorIdentity, aeval_eq_eval] at w
    rw [evalIdentity_8, g2] at u
    exact u w
  · obtain ⟨H, hH, logInProof_5⟩ : ∃ H : addSubmonoidInProof κ 1, H.IsHomogeneous 1 ∧ ∀ t : Fin 2 → κ, eval t H = (c ᵥ* M) ⬝ᵥ t := by
      generalize c ᵥ* M = v
      exact ⟨∑ k : Fin 2, C (v k) * X k, IsHomogeneous.sum _ _ _ fun k _ => isHomogeneous_C_mul_X (v k) k,
        fun t => by simp [dotProduct]⟩
    have H0 : H ≠ 0 := fun z => c0 (eq_zero_of_vecMul_eq_zero hM (dotProduct_eq_zero _ fun t => by rw [← logInProof_5, z, map_zero]))
    obtain ⟨z, hz, u⟩ := y2 H (SubfieldWittVectorCondition.totalDegreeEqM hH H0).1
    have w := a z hz
    simp only [eA] at w
    rw [logInProof_5, ← dotProduct_mulVec] at u
    exact (u w).elim

theorem genMembership_3 : SubringContainsSpecialLinear_7 := by
  intro aevalDistinct_2 κ _ _ _ f _ kt b m ι q φ Y hc h
  let _ : Algebra κ (submoduleInProof_103 κ) := (π.comp (Pi.constRingHom ℕ κ)).toAlgebra
  have coeffEqSupport : ∀ {τ : Type} (G : MvPolynomial τ κ), subfieldInProof_3 (fun _ => G) (map (algebraMap κ (submoduleInProof_103 κ)) G) := subfieldInProof_3.const
  have polynomialIdentity_3 : ∀ {τ : Type} (y : ℕ → τ → κ) (G : MvPolynomial τ κ),
      aeval (fun i => π fun n => y n i) G = π fun n => eval (y n) G := fun y G => by
    rw [aeval_def, ← eval_map]; exact (coeffEqSupport G).eval y
  choose m' m1 prodEqMul using fun j => constEqC (m := fun n => m (n + j)) (.of_forall fun n => (h.chartAtEqFderiv.pr _).1)
  choose ι' q' p1 p2 p3Impl using fun j => repEqCoeff (m := m' j) (ι := fun n => ι (n + j)) (q := fun n => q (n + j))
    ((prodEqMul j).mono fun n e => e ▸ (h.chartAtEqFderiv.pr _).2)
  choose φ' f1 using fun j => subfieldGt_7 (φ := fun n => φ (n + j)) fun n => mulBoundInProof_328 h.chartAtEqFderiv _
  have fin : ∀ G : addSubmonoidInProof κ 2, (∀ᶠ n in filterInProof_11, q n ∣ G) → G = 0 := fun G d => by_contra fun ne =>
    notMem_hyperfilter_of_finite (associatesDivisibility (fun n => (h.chartAtEqFderiv.pr n).2.prime) h.ne ne) d
  have hAevalEqEval_4 : ∀ t : ℕ → Fin 2 → κ, mvPolynomialEqAeval (ι' 0) (fun i => π fun n => t n i) = fun i => π fun n => mvPolynomialEqAeval (ι n) (t n) i :=
    fun t => by simp only [wittVectorIdentity]; exact funext fun i => (p2 0 i).eval t
  refine ⟨submoduleInProof_103 κ, _, nontrivialTensorProduct, _, filterEqOne kt, m', ι', q', φ', ⟨fun j => ⟨m1 j, p1 j⟩, fun j => ?_⟩, surjectivePolynomial_2 hc,
    fun j i α => ?_, fun P Q a c => ?_, fun G d => fin G ((p3Impl 0).mulIdentity_10 (coeffEqSupport G) d), fun l Z analyticAtInProof z0 z1Impl z2Impl t t' t0 a => ?_,
    fun l ψ R M hAlgebraMapIdentity_28 hM a P hP => by_contra fun ne => ?_⟩
  · choose c hc using h.chartAtEqFderiv.step
    exact ⟨π fun n => c (n + j), fun i => ((subfieldInProof_3.accCard (f1 j) (p2 (j + 1) i)).eq ((subfieldInProof_3.C _).mul (subfieldInProof_3.accCard (p2 j)
      (coeffEqSupport (f.F i))))).2 (.of_forall fun n => (hc (n + j) i).trans (by rw [Algebra.algebraMap_self, MvPolynomial.map_id]))⟩
  · rw [(f1 j i).coeff]
    exact monoFilterIffMem (.of_forall fun n => h.subfieldIdentity_2 _ i α)
  · choose r hr using fun x : filterEqOne kt => x.2
    rw [show (Subtype.val : filterEqOne kt → submoduleInProof_103 κ) = fun x => π fun n => (r x n : κ) from funext fun x => (hr x).symm,
      polynomialIdentity_3 fun n x => (r x n : κ)] at a c
    obtain ⟨n, u⟩ := ((filterIff_13.1 a).and (filterIff_10.1 c)).exists
    exact ⟨_, fun x => (r x n).2, u⟩
  · obtain ⟨t, rfl⟩ := existsSurjectiveFilter t
    obtain ⟨t', rfl⟩ := existsSurjectiveFilter t'
    simp only [hAevalEqEval_4, polynomialIdentity_3, filterIff_13, ← eventually_and, ← eventually_all_finset] at a
    obtain ⟨c, hc⟩ := ((a.and (Ultrafilter.eventually_not.2 (inlIdentityIffIntermediateField.not.1 t0))).mono fun n u =>
      h.one n l Z analyticAtInProof z0 z1Impl z2Impl (t n) (t' n) u.2 (by simpa only [aeval_eq_eval] using u.1)).choice
    exact ⟨π c, funext fun i => (filterIff_12.2 (hc.mono fun n e => congrFun e i)).trans (map_mul π c fun n => t n i)⟩
  · obtain ⟨e, hR⟩ := hAlgebraMapIdentity_28.hMem_15 P hP
    choose N hN using fun i k => surjectiveInProof_20 (M i k)
    obtain rfl : π.mapMatrix (Matrix.of N) = M := Matrix.ext hN
    generalize Matrix.of N = N at hM a
    rw [← RingHom.map_det, filterIff_10] at hM
    obtain ⟨z, hz⟩ : ∃ z, eval z P ≠ 0 := not_forall.1 fun u => ne (MvPolynomial.funext fun z => (u z).trans (map_zero _).symm)
    have g2 : ∀ y : Fin 3 → κ, eval y (bind₁ (Sum.elim X fun k => C (z (.inr k))) P : addSubmonoidInProof κ 2) =
        eval (Sum.elim y (z ∘ .inr)) P := fun y => by
      rw [evalIdentity_8]
      congr 2
      funext i
      cases i <;> simp
    have g0Impl : (bind₁ (Sum.elim X fun k => C (z (.inr k))) P : addSubmonoidInProof κ 2) ≠ 0 := fun u => hz (by
      rw [← Sum.elim_comp_inl_inr z, ← g2, u, map_zero])
    have g1 := (SubfieldWittVectorCondition.totalDegreeEqM (bindIsHomogeneous_3 hR (AddMonoidHom.fst ℕ ℕ) (by
      rintro (i | k)
      exacts [isHomogeneous_X κ i, isHomogeneous_C _ _])) g0Impl).1
    have a' : ∀ᶠ n in filterInProof_11, ∀ t, ∀ P' ∈ R, eval (Sum.elim (mvPolynomialEqAeval (ι n) t) ((ev κ n).mapMatrix N *ᵥ t)) P' = 0 :=
      subringGt_8 fun t => (eventually_all_finset R).2 fun P' hP' => by
      rw [← filterIff_13, ← polynomialIdentity_3 fun n => Sum.elim (mvPolynomialEqAeval (ι n) (t n)) ((ev κ n).mapMatrix N *ᵥ t n),
        ← a (fun i => π fun n => t n i) P' hP', hAevalEqEval_4]
      congr 2
      funext i
      cases i with
      | inl i => rfl
      | inr i =>
        refine Eq.trans (congrArg π (funext fun n => ?_)) (π.map_mulVec N (fun i n => t n i) i)
        exact ((ev κ n).map_mulVec N (fun i n => t n i) i).symm
    exact g0Impl (fin _ ((hM.and a').mono fun n u => qDvdG_2 aevalDistinct_2 (h.chartAtEqFderiv.pr n).2 (h.addIdentity_265 n).1 (h.addIdentity_265 n).2 (h.fx n) hAlgebraMapIdentity_28
      (fun w => u.1 (((ev κ n).map_det N).trans w)) (fun t P' hP' => by simpa only [aeval_eq_eval] using u.2 t P' hP')
      hP g1 g2))

end
end ProjectiveDynamics.CurveOrbitUltraproduct
