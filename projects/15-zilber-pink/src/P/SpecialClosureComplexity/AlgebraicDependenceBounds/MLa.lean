import P.SpecialClosureComplexity.AlgebraicDependenceBounds.RangeRestrictSubfield

set_option autoImplicit false
noncomputable section
namespace PureShimura.AlgebraicCoordinates.H.X
open MvPolynomial W V K
open BaseChangeLmulCharpolyBaseChangeTheory (subringInProof_16)
open SiegelModularVarieties.F (AlgebraicNumbersImpl)

abbrev TrdegOverCondition {e : ℕ} (B : ℝ) (k : ℕ) (a : ℂ) (t : Fin e → ℂ) : Prop :=
  SubmoduleMvPolynomialCondition (Set.univ : Set Unit) B k (fun _ => a) fun _ => (Fin.cons 1 t : Fin (e + 1) → ℂ)
abbrev ValuationSubringValuationCondition {e : ℕ} (k : ℕ) (a : ℂ) (t : Fin e → ℂ) : Prop :=
  Int (Set.univ : Set Unit) AlgebraicNumbersImpl k (fun _ => a) fun _ => (Fin.cons 1 t : Fin (e + 1) → ℂ)
def MvPolynomialSubringCondition (e : ℕ) (c : ℝ) : Prop := ∀ (t : Fin e → ℂ) (k : ℕ) (B : ℝ) (a : ℂ), AlgebraicIndependent ℚ t → ValuationSubringValuationCondition k a t →
  (∀ O, InvariantKernel.MvPolynomialAevalCondition_7 t O → a ∈ O) → EvalGtNcardCondition t 2 (Real.exp B) a → TrdegOverCondition (B + c * k) k a t
def CardMonoCondition (c : ℕ) : Prop := ∀ (κ : Type) (t : κ → ℂ) (x : Fin 2 → ℂ) Q f, (∀ i, SubmoduleMatrixCondition Q t (x i)) → SubmoduleMatrixCondition Q x f → SubmoduleMatrixCondition ((Q + 2) ^ c) t f
variable {c₃ diagonalInProof_6 r r' Q Q' Q₂ w w' ν μ : ℕ} {B a₁ a₂ c₄ : ℝ} {d d' : ℂ}
theorem sMemEval {e e' m m' : ℕ} (h : e' = e) (pt : SubfieldIntermediateFieldCondition e c₃) (cl : MvPolynomialSubringCondition e c₄) (rk : CardMonoCondition diagonalInProof_6) {t : Fin e' → ℂ} {x : Fin e → ℂ} {δ} {b : Fin r → ℂ}
    {F : Subfield ℂ} {E : IntermediateField F ℂ} {q} {u G G' K A : ℂ} (du : Dual t δ) (hF : F = subfieldInProof_5 t ⊔ .closure (.range b))
    (hb : ∀ i, SubmoduleMatrixCondition Q t (b i)) (fd : FiniteDimensional F E) (ga : IsGalois F E) (natDegreeBound : Module.finrank F E ∣ ν)
    (hx : ∀ j, x j ∈ E ∧ ez x (q j) ≠ 0 ∧ (q j).totalDegree ≤ Q ∧ ∀ i, j < i → (q j).degreeOf i = 0) (hu : u ∈ E)
    (logLeNatAbs : submoduleInProof_23 q x B w (d * (u / G))) (d0 : d ≠ 0 ∧ PowLePowRightOneLeTwoCondition B d) (hslInProof : d' ≠ 0 ∧ PowLePowRightOneLeTwoCondition B d') (instLogDetMax : TrdegOverCondition B m (d * G) x) (mInProof_3 : TrdegOverCondition B m' (d' * G') t)
    (K0 : K ≠ 0) (hK : K = ((Matrix.of fun i j => δ i (x (Fin.cast h j))).det ^ w / G) ^ w' * G' ^ w) (LatticeSubmoduleCondition : 0 < Q₂)
    (r1 : ∀ j y, y = K * (Fin.cons 1 x : Fin (e + 1) → ℂ) j → IsIntegral (subfieldInProof_5 t) y → SubmoduleMatrixCondition Q₂ t y)
    (hμ : μ = (ν * Q.factorial ^ (r + 1)) ^ (e * w)) (x1 : ExpCastNonnegCondition a₁ μ) (x2Impl : ExpCastNonnegCondition a₂ ((Q + (Q₂ + 2) ^ diagonalInProof_6 + 2) ^ (c₃ * w)))
    (hA : A = (μ * d) ^ w' * d' ^ w * (K * u ^ w')) (r2 : IsIntegral (subfieldInProof_5 t) A → ValuationSubringValuationCondition w A t) :
    TrdegOverCondition (w' * (a₁ + (B + a₂)) + w * B + c₄ * w) w A t := by
  subst h
  replace hK : K = ((Matrix.of fun i j => δ i (x j)).det ^ w / G) ^ w' * G' ^ w := hK
  have mvPowerSeries_4 := fun j => subfieldBound_4 (subfieldMembership_6 (t := t) j)
  have FS : F ≤ subringMvPolynomial_2 t := hF ▸ sup_le subfieldBound_4 (Subfield.closure_le.2 (Set.range_subset_iff.2 fun i =>
    let ⟨_, a, _, c, z⟩ := hb i; fMembership_23 a (fun m => (c m).2) mvPowerSeries_4 z))
  have hFMembershipIdentity : ∀ y ∈ E, y ∈ subringMvPolynomial_2 t := fun y k => fMembership_15 FS ((IsIntegral.of_finite F (⟨y, k⟩ : E)).map E.val)
  have RowSubmoduleCondition := fun j => hFMembershipIdentity _ (hx j).1
  have zMod_16 : (Matrix.of fun i j => δ i (x j)).det ∈ subringMvPolynomial_2 t := by
    rw [Matrix.det_apply']
    exact sum_mem fun σ _ => mul_mem (intCast_mem _ _) (prod_mem fun j _ =>
      CardDvdOfInjectiveClosureUnionTheory.adjoinLeSubmodule _ (fun a k => ⟨subfieldBound_4 k, subfieldBound_4 (CardDvdOfInjectiveClosureUnionTheory.subfieldMembership_4 du _ a k)⟩) (RowSubmoduleCondition j) (isIntegralIff_6.1 (RowSubmoduleCondition j)))
  have artinLSeries : K ∈ subringMvPolynomial_2 t := hK ▸ mul_mem (pow_mem (div_mem (pow_mem zMod_16 _)
    (fMembership_17 instLogDetMax (Set.mem_univ ()) d0 (Fin.cases (one_mem _) RowSubmoduleCondition))) _) (pow_mem (fMembership_17 mInProof_3 (Set.mem_univ ()) hslInProof (Fin.cases (one_mem _) mvPowerSeries_4)) _)
  obtain ⟨p1, p2⟩ := pt r Q _ w ν B t x δ b F E q _ du hF hb fd ga natDegreeBound (fun j => ⟨(hx j).1, rk _ t ![K * x j, K] Q₂ _ (Fin.forall_fin_two.2
    ⟨r1 j.succ _ rfl (isIntegralIff_6.1 (mul_mem artinLSeries (RowSubmoduleCondition j))), r1 0 _ (mul_one K).symm (isIntegralIff_6.1 artinLSeries)⟩) (rangeIffLeTrans 0 1 K0 (by simp) LatticeSubmoduleCondition), (hx j).2⟩) logLeNatAbs
  have i := r2 (isIntegralIff_6.1 (hA ▸ mul_mem (mul_mem (pow_mem (mul_mem (natCast_mem _ _) (fMembership_27 (isAlgebraicIff d0.2.1))) _) (pow_mem (fMembership_27 (isAlgebraicIff hslInProof.2.1)) _))
    (mul_mem artinLSeries (pow_mem (hFMembershipIdentity _ hu) _))))
  rw [← hμ] at p1
  have eA : A = (μ * (d * (u / G) * (Matrix.of fun i j => δ i (x j)).det ^ w)) ^ w' * (d' * G') ^ w := by rw [hA, hK]; ring
  obtain ⟨l1, l2Impl⟩ := valueNonposIsIntegral mInProof_3 (Set.mem_univ ())
  have evalAtomInProof : ∀ O, InvariantKernel.MvPolynomialAevalCondition_7 t O → ∀ j, 1 * t j ∈ O := fun O o j => by
    simpa using (CardDvdOfInjectiveClosureUnionTheory.adjugateEqDet o (X j) 1).2 fun μ => by rw [coeff_X]; split_ifs <;> simp
  generalize d * (u / G) * (Matrix.of fun i j => δ i (x j)).det ^ w = g at *
  refine cl t w _ A ((EqZeroOfDvdOfEvalOfRealLeOneTheory.adjoinEqTop du).restrictScalars (algebraMap ℚ AlgebraicNumbersImpl).injective) i (fun O o => eA ▸ mul_mem (pow_mem (p1 O o) _)
    (pow_mem (by simpa using l1 O 1 (Fin.cases (by simp) (evalAtomInProof O o))) _)) fun σ => (p2 σ).imp fun S => And.imp_right fun k φ a b c => ?_
  have k1Impl : ‖φ g‖ ≤ Real.exp (B + a₂) := (k φ a b c).trans (by
    rw [Real.exp_add]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast x2Impl.2) (Real.exp_pos _).le)
  have k2Impl : ‖φ (d' * G')‖ ≤ Real.exp B := (l2Impl φ).trans (mul_le_of_le_one_right (Real.exp_pos _).le (pow_le_one₀ (norm_nonneg _)
    ((pi_norm_le_iff_of_nonneg zero_le_one).2 (Fin.cases (by simp) fun j => (norm_le_pi_norm (φ ∘ t) j).trans b))))
  have k3 := x1.2
  rw [eA, map_mul, map_pow, map_pow, map_mul φ (μ : ℂ), map_natCast, norm_mul, norm_pow, norm_pow, norm_mul, Complex.norm_natCast, Real.exp_add,
    Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_add]
  gcongr

theorem natAbsNatAbsPos_2 {A : Type} {Y : Set A} {e k : ℕ} {G : A → ℂ} {s : A → Fin (e + 1) → ℂ} {y} (h : SubmoduleMvPolynomialCondition Y B k (fun y => d * G y) s) (m : y ∈ Y)
    (n : s y 0 ≠ 0) : TrdegOverCondition B k (d * (G y / s y 0 ^ k)) (afImpl (s y)) :=
  univGtX h m (s y 0)⁻¹ (by ring) fun j => (consInProof_8 n j).trans (div_eq_inv_mul _ _)
theorem sumLeCard_18 {e e' k : ℕ} (h : e' = e) (pt : SubfieldIntermediateFieldCondition e c₃) (cl : MvPolynomialSubringCondition e c₄) (rk : CardMonoCondition diagonalInProof_6) {z : Fin r → ℂ} {z' : Fin r' → ℂ}
    {A : Fin (e + 1) → Fin r → ℂ} {A' : Fin (e' + 1) → Fin r' → ℂ} {s s'} (a : ∀ j i, A j i ∈ AlgebraicNumbersImpl) (a' : ∀ j i, A' j i ∈ AlgebraicNumbersImpl)
    (u : ∀ j, s j = ∑ i, A j i * z i) (u' : ∀ j, s' j = ∑ i, A' j i * z' i) (s0 : s 0 ≠ 0) (hValueNeZero_29 : s' 0 ≠ 0) {J W W' l l' : ℂ}
    (ξ : Fin e' → Derivation ℚ ℂ ℂ) (J0Impl : J ≠ 0) (g0Impl : l * W ^ w ≠ 0) (mInProof_2 : l' * W' ^ (k + 1) ≠ 0)
    (v : derivMemW (fun j => s (j.cast (congrArg (· + 1) h))) (fun j a => ξ a (s (j.cast (congrArg (· + 1) h)))) = J * W)
    (v' : derivMemW s' (fun j a => ξ a (s' j)) = W') (co : ∃ E : IntermediateField (finrankIdentity z') ℂ, FiniteDimensional (finrankIdentity z') E ∧ IsGalois (finrankIdentity z') E ∧
      Module.finrank (finrankIdentity z') E ∣ ν ∧ finrankIdentity z ≤ E.toSubfield) (hb : ∀ i, SubmoduleMatrixCondition Q' (afImpl s') (z' i / s' 0)) {q} (q0 : ∀ j, ez (afImpl s) (q j) ≠ 0)
    (triImpl : ∀ j, (q j).totalDegree ≤ Q ∧ ∀ i, j < i → (q j).degreeOf i = 0) {i}
    (logLeNatAbs : submoduleInProof_23 q (afImpl s) B w (d * (z i * s 0 ^ (w * (e + 1)) / (l * W ^ w)))) (d0 : d ≠ 0 ∧ PowLePowRightOneLeTwoCondition B d) (hslInProof : d' ≠ 0 ∧ PowLePowRightOneLeTwoCondition B d')
    (instLogDetMax : TrdegOverCondition B (w * (e + 1) + 1) (d * (l * W ^ w / s 0 ^ (w * (e + 1) + 1))) (afImpl s))
    (mInProof_3 : TrdegOverCondition B ((k + 1) * (e' + 1) + 1) (d' * (l' * W' ^ (k + 1) / s' 0 ^ ((k + 1) * (e' + 1) + 1))) (afImpl s')) (LatticeSubmoduleCondition : 0 < Q₂)
    (r1 : ∀ j f, f = l' ^ w / l ^ (k + 1) * ((J ^ w * s 0) ^ k * (J ^ w * s j)) / s' 0 ^ w → IsIntegral (subfieldInProof_5 (afImpl s')) f → SubmoduleMatrixCondition Q₂ (afImpl s') f)
    (hμ : μ = (ν * (Q + Q').factorial ^ (r' + 1)) ^ (e * w)) (x1 : ExpCastNonnegCondition a₁ μ) (x2Impl : ExpCastNonnegCondition a₂ ((Q + Q' + (Q₂ + 2) ^ diagonalInProof_6 + 2) ^ (c₃ * w))) {f : ℂ}
    (hf : f = (μ * d) ^ (k + 1) * d' ^ w * (l' ^ w / l ^ (k + 1) * (J ^ w * z i) ^ (k + 1)))
    (r2 : IsIntegral (subfieldInProof_5 (afImpl s')) (f / s' 0 ^ w) → ValuationSubringValuationCondition w (f / s' 0 ^ w) (afImpl s')) :
    SubmoduleMvPolynomialCondition (Set.univ : Set Unit) ((k + 1 : ℕ) * (a₁ + (B + a₂)) + w * B + c₄ * w) w (fun _ => f) fun _ => s' := by
  obtain ⟨F, fd, ga, nu, le⟩ := co
  obtain ⟨δ, du, hK⟩ := evalIdentity_3 (l' := l') (w' := k + 1) h ξ s0 hValueNeZero_29 v v' g0Impl (ne_zero_pow k.succ_ne_zero (right_ne_zero_of_mul mInProof_2))
  obtain ⟨a1, a2, -⟩ := depIdentity_6 a z u s0
  have analyticAtInProof := left_ne_zero_of_mul g0Impl
  have hValueNeZero_32 := left_ne_zero_of_mul mInProof_2
  rw [show z i * s 0 ^ (w * (e + 1)) / (l * W ^ w) = z i / s 0 / (l * W ^ w / s 0 ^ (w * (e + 1) + 1)) by
    rw [div_div_div_eq, pow_succ', mul_left_comm, mul_div_mul_left _ _ s0]] at logLeNatAbs
  exact univGtX (sMemEval h pt cl rk du (depIdentity_6 a' z' u' hValueNeZero_29).2.2 (fun i => algLeCard (hb i) (Nat.le_add_left Q' Q)) fd ga nu
    (fun j => ⟨le (a2 j), q0 j, (triImpl j).1.trans (Nat.le_add_right Q Q'), (triImpl j).2⟩) (le (a1 i)) logLeNatAbs d0 hslInProof instLogDetMax mInProof_3 (by
      simp [J0Impl, analyticAtInProof, hValueNeZero_32, s0, hValueNeZero_29]) hK LatticeSubmoduleCondition (fun j f u => r1 j f (by rw [u, consInProof_8 s0]; field_simp; ring)) hμ x1 x2Impl (by
      rw [hf, mul_div_assoc, div_mul_eq_mul_div (_ * _), mul_assoc (_ / _), ← mul_pow, mul_assoc (J ^ w), mul_div_cancel₀ _ s0]) r2)
    (Set.mem_univ ()) (s' 0) (mul_div_cancel₀ _ (pow_ne_zero _ hValueNeZero_29)).symm fun j => by rw [consInProof_8 hValueNeZero_29, mul_div_cancel₀ _ hValueNeZero_29]
variable {D D' : Dt} {M M' M'' L Δ : ℕ} {z : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ} {z' : MatrixMvPolynomialCondition D'.n ℝ → Fin r' → ℂ} {β : Fin (existsFderivContDiff D) → MatrixMvPolynomialCondition D.n ℂ}
  {β' : Fin (existsFderivContDiff D') → MatrixMvPolynomialCondition D'.n ℂ} {lam mvPolynomialInProof_1020 : ℂ}
theorem elimGt_41 {κ : Type} {a} {s : _ → κ → ℂ} (h : D.OpensDifferentiableAtToMulData a) (h' : ∀ j, D.OpensDifferentiableAtToMulData (s · j)) (o : Option κ) : D.OpensDifferentiableAtToMulData fun x => o.elim (a x) (s x) := by
  cases o
  exacts [h, h' _]
theorem elimGt_7 {κ κ' : Type} {s : _ → κ → ℂ} {s' : _ → κ' → ℂ} (h : ∀ j, D.OpensDifferentiableAtToMulData (s · j)) (h' : ∀ j, D.OpensDifferentiableAtToMulData (s' · j)) (o) :
    D.OpensDifferentiableAtToMulData fun x => Sum.elim (s x) (s' x) o := by
  cases o
  exacts [h _, h' _]
theorem elimGt_55 {cd} (lam : ℂ) (A) (c : subalgebraInProof_5 D β cd) (E : RankMatrixCondition D M w z Δ) (o : Option (Fin r)) :
    D.OpensDifferentiableAtToMulData fun x => o.elim (lam * pderivDivisibility D β (sAImpl z A) x ^ w) (z x) :=
  elimGt_41 ((submoduleInProof_44 D).mul_mem ((submoduleInProof_44 D).algebraMap_mem lam) ((submoduleInProof_44 D).pow_mem (c.pderivDivisibility_3 fun j => (subringInProof_104 E A j).1.1) w)) (fun i => (E.isHomogeneousIdentity i).1.1) o
theorem pderivDivisibilityIdentity_7 {s : MatrixMvPolynomialCondition D.n ℝ → Fin (existsFderivContDiff D + 1) → ℂ} {y} {ξ : Fin (existsFderivContDiff D) → Derivation ℚ ℂ ℂ} (h : ∀ a j, ξ a (s y j) = pderivEqTotalDegree D (β a) (s · j) y) :
    derivMemW (s y) (fun j a => ξ a (s y j)) = pderivDivisibility D β s y := congrArg (derivMemW _) (funext₂ fun j a => h a j)
theorem addGtLam_2 {cd hContDiffOnEqBy A A' q q' π J} (derivationRatFunc_2 : CharZeroIsAlgClosedCondition_14) (c : subalgebraInProof_5 D β cd) (c' : subalgebraInProof_5 D' β' hContDiffOnEqBy) (E : RankMatrixCondition D M w z Δ) (E' : RankMatrixCondition D' M' w' z' Δ)
    (pt : SubfieldIntermediateFieldCondition (existsFderivContDiff D) c₃) (cl : MvPolynomialSubringCondition (existsFderivContDiff D) c₄) (rk : CardMonoCondition diagonalInProof_6) (l : MvPolynomialSubringLinLamData D w z (fun y => lam * pderivDivisibility D β (sAImpl z A) y ^ w) Q B A q d)
    (l' : MvPolynomialSubringLinLamData D' w' z' (fun y => mvPolynomialInProof_1020 * pderivDivisibility D' β' (sAImpl z' A') y ^ w') Q' B A' q' d') (natDegreeBound : M * L ∣ M'') (LatticeSubmoduleCondition : 0 < Q₂)
    (rtImpl : ∀ a y, D'.subringInProof_4 M'' (w' * w) a → mvPolynomialAeval_5 D'.X (fun x (o : Option _) => o.elim (a x) (sAImpl z' A' x)) y → ∀ f, f = a y / sAImpl z' A' y 0 ^ w →
      IsIntegral (subfieldInProof_5 (afImpl (sAImpl z' A' y))) f → SubmoduleMatrixCondition Q₂ (afImpl (sAImpl z' A' y)) f ∧ ValuationSubringValuationCondition w f (afImpl (sAImpl z' A' y)))
    (hμ : μ = (ν * (Q + Q').factorial ^ (r' + 1)) ^ (existsFderivContDiff D * w)) (x1 : ExpCastNonnegCondition a₁ μ) (x2Impl : ExpCastNonnegCondition a₂ ((Q + Q' + (Q₂ + 2) ^ diagonalInProof_6 + 2) ^ (c₃ * w)))
    (T : subringInProof_7 D D' β β' π J L) (co : EvalDistinctExpSymCondition D'.X (fun y => z (π y)) z' ν) (i : Fin r) :
    SubmoduleMvPolynomialCondition D'.X (w' * (a₁ + (B + a₂)) + w * B + c₄ * w + w * B) w
      (fun y => (μ * d) ^ w' * d' ^ w * (mvPolynomialInProof_1020 ^ w / lam ^ w' * (J y ^ w * z (π y) i) ^ w')) z' := by
  obtain ⟨h, hw⟩ := T.wr
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero E'.pos.2.2.2.1.ne'
  have fs := subringInProof_104 E A
  have hs' := fun j => (subringInProof_104 E' A' j).1.1
  have hG := elimGt_55 lam A c E
  have hG' := elimGt_55 mvPolynomialInProof_1020 A' c' E'
  obtain ⟨d0, ⟨-, a, -⟩, mulIdentity_9, triImpl, logLeNatAbs⟩ := l
  obtain ⟨hslInProof, ⟨-, a', morSubalgebraEndGt⟩, hHwHu_2, -, hSupportMonomialIdentity_2⟩ := l'
  have u : ∀ x j, sAImpl z A x j = ∑ i, A j i * z x i := fun _ _ => rfl
  have u' : ∀ x j, sAImpl z' A' x j = ∑ i, A' j i * z' x i := fun _ _ => rfl
  generalize sAImpl z A = s at *
  generalize sAImpl z' A' = s' at *
  have hs := elimGt_7 (s := fun x => s (π x)) (fun j => T.differentiableAtGtTop.2.2 _ (fs j).1.1) hs'
  have pairIdentity := subringGtMul_2 ((μ * d) ^ (k + 1) * d' ^ w) (subringGtMul_2 (mvPolynomialInProof_1020 ^ w / lam ^ (k + 1)) (subringGtPow (subringInProof_38 (T.isHomogeneousIdentity _ _ _ (E.isHomogeneousIdentity i)) natDegreeBound) (k + 1)))
  have f1 := fun j => subringInProof_38 (subringGtMul_2 (mvPolynomialInProof_1020 ^ w / lam ^ (k + 1)) (subringGtMul (subringGtPow (T.isHomogeneousIdentity _ _ _ (fs 0)) k) (T.isHomogeneousIdentity _ _ _ (fs j)))) natDegreeBound
  rw [← add_one_mul] at f1
  have hp : ∀ p : Fin r × Fin r', D'.OpensDifferentiableAtToMulData fun x => z (π x) p.1 * z' x p.2 := fun p =>
    (submoduleInProof_44 D').mul_mem (T.differentiableAtGtTop.2.2 _ (E.isHomogeneousIdentity _).1.1) (E'.isHomogeneousIdentity _).1.1
  obtain ⟨y, ⟨v1, v2⟩, ⟨v3, gLePow⟩, isDedekindDomainHeightOneSpectrum, v6⟩ := (((subalgebraInProof_138 fun o => T.differentiableAtGtTop.2.2 _ (hG o)).depGt (subalgebraInProof_138 hG')).depGt
    (((subalgebraInProof_138 (elimGt_41 pairIdentity.1.1 hs')).depGt (algebraicNumbersMvPolynomialGt fun j => elimGt_41 (f1 j).1.1 hs')).depGt ((subalgebraInProof_138 hs).depGt (subalgebraInProof_138 hp)))).ex c'
  have m := v2.1
  obtain ⟨g0Impl, s0, q0, logLeNatAbs⟩ := logLeNatAbs _ (detLogAlgebraicNumbers T.on v1)
  obtain ⟨mInProof_2, hValueNeZero_29, -, hSupportMonomialIdentity_2⟩ := hSupportMonomialIdentity_2 _ v2
  choose ξ hξ using aevalEqPolynomial derivationRatFunc_2 c' hs isDedekindDomainHeightOneSpectrum
  have b1Impl := (pderivDivisibilityIdentity_7 (s := fun x j => s (π x) (j.cast (congrArg (· + 1) h))) fun a j => hξ a (.inl _)).trans
    (hw s (fun j => (fs j).1.1) y m)
  have b2Impl := pderivDivisibilityIdentity_7 (s := s') fun a j => hξ a (.inr j)
  have b3Impl := natAbsNatAbsPos_2 mulIdentity_9 (T.on.1 m) s0
  have b4Impl := natAbsNatAbsPos_2 hHwHu_2 m hValueNeZero_29
  have pointSubmoduleLePow := fun j f u v => (rtImpl _ y (f1 j) (gLePow j) f u v).1
  have phiInProof := fun v => (rtImpl _ y pairIdentity v3 _ rfl v).2
  have := sumLeCard_18 h pt cl rk a a' (u (π y)) (u' y) s0 hValueNeZero_29 ξ (T.differentiableAtGtTop.1 y m) g0Impl mInProof_2 b1Impl b2Impl (co.2 y m (ySubsetDetLog v6)) (fun i => (hSupportMonomialIdentity_2 i).1) q0 triImpl
    (logLeNatAbs i).2 ⟨d0.1, d0.2.1⟩ ⟨hslInProof.1, hslInProof.2.1⟩ b3Impl b4Impl LatticeSubmoduleCondition pointSubmoduleLePow hμ x1 x2Impl rfl phiInProof
  simpa only [mul_one] using (BaseChangeLmulCharpolyBaseChangeTheory.mvPolynomialLin _ _ _ _ _ B _ 1 _ _ z' one_pos (optionEquivLeftSurjective_2 v3 this)).1 morSubalgebraEndGt
def b1Impl (e : ℕ) (Y : ℝ) : ℝ := e * Y * (Y + (Y + 1) * ((Y + Y) * (Y + Y)))
def b2Impl (c₂ c₃ diagonalInProof_6 : ℕ) (Y : ℝ) : ℝ := c₃ * Y * (Y + Y + diagonalInProof_6 * (c₂ * (Y + (Y + (Y + Y)) + 1 + Y + 1 + 2 + 1) + 2 + 1) + 1 + 2 + 1)
def b3Impl (a₁ a₂ c Y : ℝ) : ℝ := Y * (a₁ + (Y + a₂)) + Y * Y + c * Y + Y * Y
theorem lamLeExp (h : submoduleRatFunc D M w z β lam Q B) (l : Q' ≤ Q) : submoduleRatFunc D M w z β lam Q' B :=
  let ⟨a, b, S, c, d⟩ := h; ⟨a, b, S, ⟨c.1, fun k u => c.2 k (u.trans l)⟩, d⟩
theorem mulMemOfReal (adjoinIffDetMatrix : ElimMvPolynomialCondition) (derivationRatFunc_2 : CharZeroIsAlgClosedCondition_14) (cl : InvariantKernel.AlgebraicIndependentUnivCondition) (singleMembershipValuationSubring : SubringElimCondition) (pt : ∀ e, ∃ c, SubfieldIntermediateFieldCondition e c) (natDegreeEqQ : FrameCardCondition) : MatrixAckCondition := fun n => by
  choose c₃ pt using pt
  choose c₄ cl using cl
  obtain ⟨diagonalInProof_6, rk⟩ := CardMulLeLeDivIffMulLeTheory.rangeIffUniv 2
  obtain ⟨c₁, natDegreeEqQ⟩ := natDegreeEqQ n
  obtain ⟨c₂, rtImpl⟩ := singleMembershipValuationSubring n
  obtain ⟨c, hc⟩ := valuationIdentity_2 (P := fun e c => c₁ ≤ c ∧ ∀ x : ℝ, x ≥ 0 → |b3Impl (b1Impl e ((x + 2) ^ c₁ + x)) (b2Impl c₂ (c₃ e) diagonalInProof_6 ((x + 2) ^ c₁ + x)) |c₄ e|
      ((x + 2) ^ c₁ + x)| ≤ (x + 2) ^ c) (fun e => (Filter.eventually_ge_atTop c₁).and (show valuationSubringInProof _ by
    simp only [b1Impl, b2Impl, b3Impl]
    with_reducible_and_instances repeat' first | exact valuationSubringInProof.idImpl | exact valuationSubringInProof.const _ | apply valuationSubringInProof.add | apply valuationSubringInProof.mul | apply valuationSubringInProof.pow)) n
  refine ⟨c, fun D D' r r' M M' w w' z z' Δ β β' lam mvPolynomialInProof_1020 B L ν hn hn' hM hM' constantZeroImpl hLNonneg hValuePos_28 E E' la la' => ?_⟩
  obtain ⟨h1, h2⟩ := hc (existsFderivContDiff D) (((Nat.div_le_self _ _).trans (Matrix.rank_le_width _)).trans hn)
  obtain ⟨Q, A, q, d, l⟩ := natDegreeEqQ D r M w z Δ hn hM E β lam B constantZeroImpl (lamLeExp la (Nat.pow_le_pow_right (by omega) h1))
  obtain ⟨Q', A', q', d', l'⟩ := natDegreeEqQ D' r' M' w' z' Δ hn' hM' E' β' mvPolynomialInProof_1020 B constantZeroImpl (lamLeExp la' (Nat.pow_le_pow_right (by omega) h1))
  obtain ⟨cd, k⟩ := ex adjoinIffDetMatrix la.1
  obtain ⟨hContDiffOnEqBy, k'⟩ := ex adjoinIffDetMatrix la'.1
  have p0 : 0 ≤ Real.log (L * ν) := by exact_mod_cast Real.log_natCast_nonneg (L * ν)
  have p1 : ((L * ν : ℕ) : ℝ) = Real.exp (Real.log (L * ν)) := by rw [Real.exp_log (by positivity), Nat.cast_mul]
  generalize Real.log (L * ν) = u at *
  have D0Impl : (0 : ℝ) ≤ Δ := Δ.cast_nonneg
  have p2 : (Δ + B + 2) ^ c₁ ≤ (Δ + B + u + 2) ^ c₁ := pow_le_pow_left₀ (by positivity) (by linarith) _
  have p3Impl : 0 ≤ (Δ + B + 2) ^ c₁ := by positivity
  replace h2 := (le_abs_self _).trans (h2 (Δ + B + u) (by positivity))
  generalize (Δ + B + 2) ^ c₁ = B₁ at *
  obtain ⟨y1Impl, y2, hRLeY⟩ : B₁ ≤ (Δ + B + u + 2) ^ c₁ + (Δ + B + u) ∧ Δ ≤ (Δ + B + u + 2) ^ c₁ + (Δ + B + u) ∧
    u ≤ (Δ + B + u + 2) ^ c₁ + (Δ + B + u) := ⟨by linarith, by linarith, by linarith⟩
  generalize (Δ + B + u + 2) ^ c₁ + (Δ + B + u) = Y at *
  have maxInProof : ∀ {a : ℕ}, a ≤ Δ → (a : ℝ) ≤ Y := fun h => (Nat.cast_le.2 h).trans y2
  have ofRealInv : ExpCastNonnegCondition Y (L * ν) := ⟨p0.trans hRLeY, p1.trans_le (Real.exp_le_exp.2 hRLeY)⟩
  have hAddEqCastAdd : ((Q + Q' : ℕ) : ℝ) ≤ Y + Y := (Nat.cast_add _ _).trans_le (add_le_add (l.d0.2.2.trans y1Impl) (l'.d0.2.2.trans y1Impl))
  have expSymPowerSeries := maxInProof (le_self_add.trans E.pos.2.2.2.2)
  have hMaxIdentity_22 := maxInProof (le_self_add.trans E'.pos.2.2.2.2)
  have hMulEqCastMul : ∀ a : ℕ, ((a * w : ℕ) : ℝ) ≤ a * Y := fun a => (Nat.cast_mul _ _).trans_le (mul_le_mul_of_nonneg_left expSymPowerSeries a.cast_nonneg)
  have x1 : ExpCastNonnegCondition (b1Impl (existsFderivContDiff D) Y) _ := ((ofRealInv.le (Nat.le_mul_of_pos_left ν hLNonneg)).mul ((ExpCastNonnegCondition.cardEqAlgebraMap hAddEqCastAdd).pow ((Nat.cast_succ r').trans_le
    (add_le_add_left (maxInProof (le_add_self.trans E'.pos.2.2.2.2)) 1)))).pow (hMulEqCastMul _)
  have x2Impl : ExpCastNonnegCondition (b2Impl c₂ (c₃ (existsFderivContDiff D)) diagonalInProof_6 Y) _ := ((ExpCastNonnegCondition.subringLinearMap hAddEqCastAdd).add (((((ExpCastNonnegCondition.subringLinearMap y2).add ((ExpCastNonnegCondition.subringLinearMap (maxInProof hM')).mul ((ExpCastNonnegCondition.subringLinearMap (maxInProof hM)).mul
    (ofRealInv.le (Nat.le_mul_of_pos_right L hValuePos_28))))).add (.subringLinearMap expSymPowerSeries)).starIdentity.pow le_rfl).starIdentity.pow le_rfl)).starIdentity.pow (hMulEqCastMul _)
  have z1Impl := x1.1
  have z2Impl := x2Impl.1
  have powMemAddSubmonoid := ofRealInv.1
  have finCasesExacts := abs_nonneg (c₄ (existsFderivContDiff D))
  refine ⟨_, ?_, ConsInjectiveIffLinearIndependentTheory.mono (ConsInjectiveIffLinearIndependentTheory.mul (ConsInjectiveIffLinearIndependentTheory.pow (ConsInjectiveIffLinearIndependentTheory.mul x1.aevalIdentity_26 l.d0.2.1) w') (ConsInjectiveIffLinearIndependentTheory.pow l'.d0.2.1 w)) (.trans ?_ h2), fun π J T co i =>
    generalPositionDominates (addGtLam_2 derivationRatFunc_2 k k' E E' (pt _) (cl _) rk l l' (dvd_mul_left _ M') (Nat.pow_pos (Nat.succ_pos _)) (fun a y f v _ e => e ▸
      (rtImpl D' r' M' w' z' Δ hn' hM' E' A' _ w a y l'.lin.1 (Nat.mul_pos E'.pos.2.1 (Nat.mul_pos E.pos.2.1 hLNonneg)) (dvd_mul_right _ _) f v).2.2)
      rfl x1 x2Impl T co i) (.trans ?_ h2)⟩
  · exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (Nat.cast_ne_zero.2 (Nat.pow_pos (Nat.mul_pos hValuePos_28 (Nat.pow_pos (Nat.factorial_pos _)))).ne')
      l.d0.1)) (pow_ne_zero _ l'.d0.1)
  · exact (add_le_add (mul_le_mul hMaxIdentity_22 (by linarith) (by linarith) powMemAddSubmonoid) (mul_le_mul expSymPowerSeries y1Impl p3Impl powMemAddSubmonoid)).trans
      ((le_add_of_nonneg_right (mul_nonneg finCasesExacts powMemAddSubmonoid)).trans (le_add_of_nonneg_right (mul_nonneg powMemAddSubmonoid powMemAddSubmonoid)))
  · exact add_le_add (add_le_add (add_le_add (mul_le_mul hMaxIdentity_22 (by linarith) (by linarith) powMemAddSubmonoid) (mul_le_mul expSymPowerSeries y1Impl p3Impl powMemAddSubmonoid))
      (mul_le_mul (le_abs_self _) expSymPowerSeries w.cast_nonneg finCasesExacts)) (mul_le_mul expSymPowerSeries y1Impl p3Impl powMemAddSubmonoid)

end PureShimura.AlgebraicCoordinates.H.X
