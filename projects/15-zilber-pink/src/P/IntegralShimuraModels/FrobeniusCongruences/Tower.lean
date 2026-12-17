import P.IntegralShimuraModels.FrobeniusCongruences.EqvNoncommRing
import P.IntegralShimuraModels.FrobeniusCongruences.CanonicalHeights

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.HeckeFrobenius.Q
open Matrix PureShimura.L PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof PureShimura.GradedRingModels.subgroupInProof.AlgebraicNumbersMatrixIntermediate PureShimura.IntegralExpansions
open PureShimura.HeckeFrobenius.P hiding mvPolynomialInProof_3
open PureShimura.AdelicGaloisAction.ShimuraDatumOperations (mulIdentity_7 injectiveInProof_5)
open PureShimura.AdelicGaloisAction (PrimrecConstCondition isAlgebraicIff mapMatrixIdentity_8 expSym_3 isSymmInProof expSym_2 expSym_5 expSym_4 linExpSym matrixEqZero_4 subMembershipLePow)
open PureShimura.matrixInProof_3 (valuationSubringInProof DenEqvCondition Eqv subalgebraMvPolynomial DimFinrankCondition ContainsSpecialLinearImpl idealEqFinrank algebraicIndependentEqZero mvPolynomialInProof_3 ActValidCondition MvPolynomialIsHomogeneousCondition_4 submoduleAddSubmonoid)
variable {D : Dt} {p d M N j e : ℕ} {v : valuationSubringInProof p} {V : ValuationSubring ℂ} {C : D.BaseBaseIsAlgebraicYData} {T : subgroupInProof} {o : SubgroupMatRangeMatData T D} {m : T.AlgebraicNumbersMatrixIntermediate} {g g' : T.G}
  {γ γ' : memPts D.n} {A : Subgroup T.G} {x x' : T.X} {σ : ℂ ≃+* ℂ} {u : ℕ → FlipCondition D.n ℤ} {E : FlipCondition D.n ℂ} {c y y' : MatrixMvPolynomialCondition D.n ℝ} {𝔱 : CoeffConstantZeroCondition D.n}

theorem matEqMul (h : o.mat g = isAlgebraicIff γ.1) (k : o.mat g' = isAlgebraicIff γ'.1) : o.mat (g * g') = isAlgebraicIff (γ * γ').1 := by rw [map_mul, h, k, ← mulIdentity_7]; rfl
theorem mulEqOne_35 (h : o.mat g = isAlgebraicIff γ.1) : o.mat g⁻¹ = isAlgebraicIff γ⁻¹.1 :=
  left_inv_eq_right_inv (a := isAlgebraicIff γ.1) (by rw [← h, ← map_mul, inv_mul_cancel, map_one]) (idealIdentityIdentity (R := ℚ) γ).1
theorem matEqPow_2 (h : o.mat g = isAlgebraicIff γ.1) (n : ℕ) : o.mat (g ^ n) = isAlgebraicIff (γ ^ n).1 := by
  induction n with
  | zero => rw [pow_zero, pow_zero, map_one]; exact matrixEqOne_5.symm
  | succ n i => rw [pow_succ, pow_succ]; exact matEqMul i h
theorem arithmeticActionIdentity_41 (h : o.mat g = isAlgebraicIff γ.1) (x : T.X) : o.pr (g • x) = arithmeticAction γ (o.pr x) := by rw [o.eqv, h, arithmeticActionMulIdentity]
theorem secAdjoinIffEq (t : ℂˣ) (x : T.X) : o.pr (t • x) = o.pr x := ((o.im.2 _ _).2 ⟨t, rfl⟩).symm
theorem subMembershipMatMem (x : T.X) : o.pr x ∈ D.X := o.im.1.le ⟨x, rfl⟩
theorem subMembershipIff_3 (is : Is o 1 C M m) : g ∈ m.Γ ↔ ∃ γ ∈ D.subMembership M, o.mat g = isAlgebraicIff γ.1 := by simpa using is.subMembership g
theorem matIdentity_2 (is : Is o 1 C M m) (h : γ ∈ D.subMembership M) : ∃ g ∈ m.Γ, o.mat g = isAlgebraicIff γ.1 :=
  let ⟨g, e⟩ := (o.inj.2 _).2 (existsRatLogSubsemiringDep h); ⟨g, (subMembershipIff_3 is).2 ⟨γ, h, e⟩, e⟩
theorem botLtIdentity (D : Dt) : DenEqvCondition D D 1 1 := by
  have h : D.Hom D 1 := ⟨by simp, fun y hy => by simpa using hy⟩
  exact ⟨one_pos, h, 1, h, one_mul _, one_mul _, fun i j => by simp only [one_apply]; split_ifs <;> simp⟩
theorem towerImpl (detMatrix : MatrixMatrixCondition_3) (C : D.BaseBaseIsAlgebraicYData) : ∃ (T : subgroupInProof) (o : SubgroupMatRangeMatData T D) (m : T.AlgebraicNumbersMatrixIntermediate), Is o 1 C 3 m :=
  let ⟨T, o, h⟩ := detMatrix D 1 (fun _ => D) (fun _ => C) (fun _ => 1) (fun _ => 3) one_pos fun _ => ⟨⟨1, botLtIdentity D⟩, three_pos, dvd_rfl⟩
  ⟨T, o, h 0⟩
theorem unfoldEqInProof {t : ℂˣ} (h : ∀ i, T.ev (t • x) (m.z i) = T.ev x (m.z i)) : t = 1 := by
  obtain ⟨c, k, n⟩ := ((m.pts _).1 ⟨x, rfl⟩).1
  obtain ⟨i, r⟩ := Finsupp.support_nonempty_iff.2 (show c ≠ 0 by rintro rfl; exact m.hDegreeEqE.1.ne (by simpa using m.hDegreeEqE.2 _ k))
  exact Units.ext ((mul_eq_right₀ (n i r)).1 (by simpa using (m.z1Impl i t x).symm.trans (h i)))
theorem coprimeInProof {n : ℕ} (hp : p.Prime) (h : N ∈ ActValidCondition n p) : N.Coprime p :=
  ((Nat.Prime.coprime_iff_not_dvd hp).2 fun k => h.2 p hp k (Dvd.intro _ rfl)).symm
theorem nPos (hp : p.Prime) (h : N.Coprime p) : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; exact hp.one_lt.ne' (by simpa using h))
theorem algEquivRefl (inj : ValuationSubringAevalCondition) (G : TwoFamGenSymData m V p) {I τ} (c : OverValuationCondition m V x I τ) (r : m.RationalPointInProof AlgebraicNumbersImpl x) : endInProof m V (p ^ 0) 1 1 AlgEquiv.refl x I τ :=
  ⟨⟨c, r⟩, ⟨fun _ _ => by simp, by simp⟩, fun i => ⟨subringInProof_116 inj G c (m.lamMembership V i), fun j a => by simp [mul_comm]⟩⟩
def RationalPointAlgebraicNumbers_4 (C : D.BaseBaseIsAlgebraicYData) (o : SubgroupMatRangeMatData T D) (m : T.AlgebraicNumbersMatrixIntermediate) (x : T.X) (σ : ℂ ≃+* ℂ) : Prop := (∀ i, σ (T.ev x (m.z i)) = T.ev x (m.z i)) ∧
  ∀ y y' u, C.SrcTgtCoreConditionToRData σ y y' u → ∃ Ψ, ClosedAppSubAppData C o m 3 σ u Ψ
theorem evalEqZero_22 (is : Is o 1 C 3 m) (r : m.RationalPointInProof AlgebraicNumbersImpl x) : ∃ K : dualNumber, FiniteDimensional ℚ K ∧ m.RationalPointInProof K x ∧ ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ K, σ a = a) →
    ∀ x', m.RationalPointInProof K x' → RationalPointAlgebraicNumbers_4 C o m x' σ := by
  obtain ⟨ζ, a, h⟩ := is.dimEqDim
  refine ⟨.adjoin ℚ (Set.range fun i : Option m.κ => i.elim ζ fun i => T.ev x (m.z i)), IntermediateField.finiteDimensional_adjoin
    (Set.forall_mem_range.2 (Option.forall.2 ⟨a.isIntegral, fun i => (mem_algebraicClosure_iff.1 (r i)).isIntegral⟩)),
    fun i => IntermediateField.subset_adjoin _ _ ⟨some i, rfl⟩, fun σ f x' k => ⟨fun i => f _ (k i), fun y y' u n => ?_⟩⟩
  simpa only [ClosedAppSubAppData, adjoinIff, Matrix.one_mul, Matrix.mul_one] using
    h σ y y' u (f _ (IntermediateField.subset_adjoin _ _ ⟨none, rfl⟩)) n (C.wf _ _ _ _ n).2.2.1
def intermediateFieldMatrix (C : D.BaseBaseIsAlgebraicYData) (o : SubgroupMatRangeMatData T D) (m : T.AlgebraicNumbersMatrixIntermediate) (v : valuationSubringInProof p) : Prop := ∀ σ y y' u Ψ (N : ℕ) j A, C.SrcTgtCoreConditionToRData σ y y' u → expSym 3 (u 3) 1 →
  ClosedAppSubAppData C o m 3 σ u Ψ → N.Coprime p → SubalgebraCondition_5 v o (3 * N) j A → (∀ f, Ψ f ∈ T.aevalEqU A ↔ f ∈ T.aevalEqU A) ∧ ∀ d ∈ m.Γ, ∀ d' ∈ m.Γ,
    (∀ f ∈ T.aevalEqU A, Ψ (T.ρ d f) = T.ρ d' (Ψ f)) → ValuationAlgebraMapCondition v N j (isAlgebraicIff (u (N * p ^ j)) * o.mat d) (o.mat d' * isAlgebraicIff (u (N * p ^ j)))
section
variable (P : diagonalFMembership D E) (i : elimInProof_6 v E)
include P i
theorem gMemA_2 (l : SubalgebraCondition_5 v o N j A) (g : T.G) : ∀ γ ∈ D.subMembership (N * p ^ j), o.mat g = isAlgebraicIff γ.1 → g ∈ A := fun γ h e =>
  (l g).2 ⟨γ, ⟨subMembershipLePow (Dvd.intro _ rfl) h, matrixEqOne_5 (n := D.n) ▸ (eqvExpSym P i (zModEqOne h)).2⟩, e⟩
theorem powIffEqv (hp : p.Prime) (inlInr_2 : 0 < N) (k : AdelicGaloisAction.ExpSymMatrixCondition u) {α} :
    ValuationAlgebraMapCondition v N j α (isAlgebraicIff (u (N * p ^ j))) ↔ Eqv p N α (isAlgebraicIff (u N)) ∧ subalgebraMvPolynomial v D j α (isAlgebraicIff (u (p ^ j))) := by
  have z := Nat.mul_pos inlInr_2 (pow_pos hp.pos j)
  have a := eqvInProof_9 (l := p) (k N _ z (Dvd.intro _ rfl))
  have b := (subringMembershipSubIdentity (v := v) (k (p ^ j) _ z (Dvd.intro_left _ rfl))).r i.1
  rw [ValuationAlgebraMapCondition, iffElimCondition P i, iffElimCondition P i]
  exact and_congr ⟨fun h => eqvE h (eqvInProof a), fun h => eqvE h a⟩
    ⟨fun h => (h.add b.existsCharZeroIsAlgClosed).subringLinearMap (by noncomm_ring), fun h => (h.add b).subringLinearMap (by noncomm_ring)⟩
theorem mulPosThreePos_2 (hp : p.Prime) (mk : intermediateFieldMatrix C o m v) (f : RationalPointAlgebraicNumbers_4 C o m x σ) (n : C.SrcTgtCoreConditionToRData σ (o.pr x) (o.pr x) u) (k : N.Coprime p)
    (l : SubalgebraCondition_5 v o (3 * N) j A) (le : A ≤ m.Γ) {Ψ} (a : ClosedAppSubAppData C o m 3 σ u Ψ) : toRingHomInProof m σ Ψ A x := by
  obtain ⟨s, h⟩ := a.2.2 _ A (Nat.mul_pos (Nat.mul_pos three_pos (nPos hp k)) (pow_pos hp.pos j)) (gMemA_2 P i l) x x u n expSym_3
  obtain rfl := unfoldEqInProof (t := s) fun i => by rw [← f.1, ← h _ (wMemSubmodule le (m.fMembership_2 i)), a.2.1]
  exact ⟨a.1, a.2.1, (mk σ _ _ u Ψ N j A n (C.wf _ _ _ _ n).2.2.1 a k l).1, by rwa [one_smul] at h⟩
theorem factorialMat (selSubDep : TopCanonicalHeightsCondition) (is : Is o 1 C 3 m) (G : TwoFamGenSymData m v.V p) (cp : m.DifferentiableExpCondition_2 v.V) (mk : intermediateFieldMatrix C o m v) {s Φ I τ}
    (B : endInProof m v.V (p ^ e) s g Φ x I τ) (F : IsAlgebraicCoeffCondition v.V (p ^ e) σ) (f : RationalPointAlgebraicNumbers_4 C o m x σ) (n : C.SrcTgtCoreConditionToRData σ (o.pr x) (o.pr x) u) (k : N.Coprime p)
    (l : SubalgebraCondition_5 v o (3 * N) j A) (L : subringInProof m A) (etaleLam : m.Et v.V A) : numberFieldHeight v 3 (ixImpl m m g).factorial N j (o.mat g) u := fun γ h => by
  obtain ⟨Ψ, a⟩ := f.2 _ _ u n
  obtain ⟨g₀, r, q⟩ := matIdentity_2 is h
  obtain ⟨d, d1, d2, d3⟩ := selSubDep T m v.V p G e s g Φ x I τ σ Ψ A B F (mulPosThreePos_2 P i G.1 mk f n k l L.2.1 a) L etaleLam cp g₀ r
  obtain ⟨b, -, b1Impl⟩ := (subMembershipIff_3 is).1 d1.1
  obtain ⟨b', -, b2Impl⟩ := (subMembershipIff_3 is (g := g * d * g⁻¹)).1 d1.2
  obtain ⟨w, w1Impl, w2Impl⟩ := (l _).1 d2
  obtain rfl : b⁻¹ * γ ^ _ = w := Units.ext (injectiveInProof_5 ((matEqMul (mulEqOne_35 b1Impl) (matEqPow_2 q _)).symm.trans w2Impl))
  have := (mk σ _ _ u Ψ N j A n (C.wf _ _ _ _ n).2.2.1 a k l).2 d d1.1 _ d1.2 d3
  refine ⟨b, b', ⟨subMembershipLePow (Dvd.intro_left _ rfl) w1Impl.1, w1Impl.2⟩, show isAlgebraicIff b'.1 * _ = _ * isAlgebraicIff b.1 from ?_, ?_⟩
  · rw [← b1Impl, ← b2Impl, ← map_mul, ← map_mul, inv_mul_cancel_right]
  · rwa [b1Impl, show o.mat ((MulAut.conj g).toMonoidHom d) = _ from b2Impl] at this
end
theorem submoduleSpanMono_2 {ι : Type} (b : Module.Basis ι ℂ (MatrixMvPolynomialCondition D.n ℂ)) {h} (a : h ∈ integralBound 𝔱) (k : ∀ i, ∃ l : ℤ, ad D.L ℂ h *ᵥ b i = (l : ℂ) • b i) :
    Cc 𝔱 h := ⟨Submodule.span_mono (by rintro _ ⟨x, r, rfl⟩; exact ⟨_, Submodule.subset_span ⟨x, r, rfl⟩, rfl⟩) a, fun x l x0 q => by
  classical
  choose χ k using k
  obtain ⟨i, n⟩ := not_forall.1 (mt b.forall_coord_eq_zero_iff.1 x0)
  have := LinearMap.congr_fun (b.ext (f₁ := b.coord i ∘ₗ (ad D.L ℂ h).mulVecLin) (f₂ := (χ i : ℂ) • b.coord i) fun s => by
    by_cases z : s = i <;> simp [k, z]) x
  rw [LinearMap.comp_apply, mulVecLin_apply, q, map_smul] at this
  exact ⟨χ i, mul_right_cancel₀ n this⟩⟩
theorem existsHaveIAdjoinMembership (G : TwoFamGenSymData m V p) : ∃ (κ : Type) (_ : Field κ) (r : m.A V ⊤ →+* κ), mvPowerSeries r := by
  obtain ⟨-, _, _, _, -, h⟩ := G
  haveI := h.adjoinMembership_2
  refine ⟨FractionRing (m.A V ⊤ ⧸ m.aevalIdentity_2 V ⊤), inferInstance, (algebraMap (m.A V ⊤ ⧸ m.aevalIdentity_2 V ⊤) _).comp (Ideal.Quotient.mk _), fun a =>
    (map_eq_zero_iff _ (IsFractionRing.injective (m.A V ⊤ ⧸ m.aevalIdentity_2 V ⊤) _)).trans Ideal.Quotient.eq_zero_iff_mem, fun b => ?_⟩
  obtain ⟨a, a', -, rfl⟩ := IsFractionRing.div_surjective (A := m.A V ⊤ ⧸ m.aevalIdentity_2 V ⊤) b
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a'
  exact ⟨a, a', rfl⟩
theorem matrixMapApply {h δ} (k : M ∣ N) (t : DimFinrankCondition v 𝔱 N h δ) : DimFinrankCondition v 𝔱 M h δ := ⟨t.1, t.2.1, eqvInProof_21 k t.2.2.1, t.2.2.2⟩
theorem coprimeGtThreePosGt : expAevalIdentity fun p _ => p ≠ 3 := impMulPos (coprimeGt three_pos) fun p _ _ h => by rintro rfl; simp at h
theorem existsRationalPointAlgebraicNumbers_2 (inj : ValuationSubringAevalCondition) (ofNatCond : logHeightDistinct) (injKey : ProConditionFamCondition) (aevalMemSubmodule : StarCastGtCondition) (tor : TorsionPointsIsOfFinAddOrder) (t1 : ContainsSpecialLinearComapIdentity) (logLeNatAbs : SubmoduleCompletionCoprimeCondition) (one : One D 𝔱) (ρ : SubmoduleMatrixCondition D 𝔱)
    (is : Is o 1 C 3 m) : ∃ x, o.pr x = D.y₀ ∧ m.RationalPointInProof AlgebraicNumbersImpl x ∧ (expAevalIdentity fun p v => TwoFamGenSymData m v.V p ∧ m.DifferentiableExpCondition_2 v.V ∧ m.Pt v.V x) ∧ FiniteDimensionalValuationSubring fun p v =>
      ∃ δ, PrimrecPrimrecRelCondition v D.y₀ 𝔱 (o.mat δ) ∧ (∀ (t : ℂˣ) I τ, OverValuationCondition m v.V (t • x) I τ → m.RationalPointInProof AlgebraicNumbersImpl (t • x) → ∃ s Φ, endInProof m v.V p s δ Φ (t • x) I τ) ∧
        ∀ (N : ℕ) j A, N.Coprime p → SubalgebraCondition_5 v o (3 * N) j A → subringInProof m A → m.Et v.V A := by
  obtain ⟨K, d, x, _, d0, pxImpl, r, h⟩ := ofNatCond D 𝔱 ρ C 3 T o m one three_pos dvd_rfl is
  have r' : m.RationalPointInProof AlgebraicNumbersImpl x := fun i => mem_algebraicClosure_iff.2 ((Algebra.IsAlgebraic.isAlgebraic (⟨_, r i⟩ : K)).algHom K.val)
  refine ⟨x, pxImpl, r', impMulPos (impPrimeGt h) fun _ _ _ a => ⟨a.1, a.2.1, a.2.2.1⟩, impValuationSubring (maxGt (maxGt (onePosMatrixGt K)
    (tor D _ 𝔱 (3 * d) one.1 (by positivity))) (primeImp (maxGt_2 (maxGt_2 (impPrimeGt h) coprimeGtThreePosGt)
      ((logLeNatAbs D C 3 T o m three_pos dvd_rfl is).2.2 _ 𝔱 one.1)))) ?_⟩
  rintro p v hp ⟨⟨sp, tr⟩, ⟨⟨G, -, pt, -, h⟩, p3Impl⟩, logLeNatAbs⟩
  have w : ∀ s i, ∃ l : ℤ, ad D.L ℂ (ρ.e (s, 1)) *ᵥ ρ.e i = (l : ℂ) • ρ.e i := fun s i =>
    ⟨if s = i.1 then 1 - i.2.1 else 0, by rw [ρ.wt]; split_ifs <;> simp⟩
  choose δ' h' using fun j : Fin T.n => tr _ (submoduleSpanMono_2 ρ.e (ρ.tor (ρ.J (j.cast o.can.2))) (w _))
  choose δ e using fun j => (o.inj.2 (δ' j)).2 ⟨_, (h' j).1.choose_spec⟩
  obtain rfl := funext e
  obtain ⟨κ, _, r, R⟩ := existsHaveIAdjoinMembership G
  obtain ⟨s, Φ, φ, f1, f2⟩ := h sp v.lt κ r δ R h'
  have b := injKey T m m v.V p κ κ r r G G R R x s δ Φ φ f1 f2
  have k : ∀ L : List (Fin T.n), let a := (L.map fun j => ρ.e (ρ.J (j.cast o.can.2), 1)).sum
      (a ∈ integralBound 𝔱 ∧ ∀ i, ∃ l : ℤ, ad D.L ℂ a *ᵥ ρ.e i = (l : ℂ) • ρ.e i) ∧ DimFinrankCondition v 𝔱 3 a (o.mat (L.map δ).prod) := fun L => by
    induction L with
    | nil => exact ⟨⟨zero_mem _, fun i => ⟨0, by simp [valueEqZero]⟩⟩, by
        rw [List.map_nil, List.map_nil, List.prod_nil, map_one, List.sum_nil]
        refine ⟨⟨0, by simpa using botLtIdentity D⟩, fun a _ => one_mulVec a, eqvInProof_2, fun y k l y0Impl a b => ?_⟩
        rw [valueEqZero, zero_mulVec, eq_comm, smul_eq_zero_iff_left y0Impl, Int.cast_eq_zero] at a
        rw [singleIdentity_4, one_mulVec] at b
        rw [a, ← smul_left_injective ℂ y0Impl ((one_smul ℂ y).trans b), map_one, zpow_zero]⟩
    | cons j L k =>
      simp only [List.map_cons, List.sum_cons, List.prod_cons, map_mul]
      exact ⟨⟨add_mem (ρ.tor _) k.1.1, fun i => let ⟨l, a⟩ := w (ρ.J (j.cast o.can.2)) i; let ⟨l', b⟩ := k.1.2 i
        ⟨l + l', by rw [addIdentity_2, add_mulVec, a, b, Int.cast_add, add_smul]⟩⟩, ((t1 D _ 𝔱 one.1).2 p v 3 _ _ _ _ hp p3Impl
          (submoduleSpanMono_2 ρ.e (ρ.tor _) (w _)) (submoduleSpanMono_2 ρ.e k.1.1 k.1.2) (matrixMapApply (Dvd.intro _ rfl) (h' j)) k.2).1⟩
  have ty : PrimrecPrimrecRelCondition v D.y₀ 𝔱 (o.mat (List.ofFn δ).prod) := by
    have := (k (List.finRange _)).2
    rwa [← Fin.sum_univ_def, ← List.ofFn_eq_map, show ∑ i : Fin T.n, ρ.e (ρ.J (i.cast o.can.2), 1) = Complex.I • comapIdentity D.y₀ from
      ((finCongr o.can.2).sum_comp fun j => ρ.e (ρ.J j, 1)).trans ρ.subgroupZMod_3.symm] at this
  refine ⟨_, ty, b, fun N j A c l L => ?_⟩
  obtain ⟨I, τ, t⟩ := (inj T m v.V p G _).1 ((one_smul ℂˣ x).symm ▸ pt : m.Pt v.V ((1 : ℂˣ) • x))
  obtain ⟨s', Φ', B⟩ := b 1 I τ t ((one_smul ℂˣ x).symm ▸ r')
  exact aevalMemSubmodule T m v.V p G _ _ _ _ _ _ A B L (logLeNatAbs N j A _ c l ty)
theorem detMatrixInj_3 (epImpl : GaloisActionOnPoints.IsAlgebraicSubringCondition_2) (e2 : GaloisActionOnPoints.OfRealCondition) : SubgroupZModModelCondition_3 := by
  intro _ tendstoGtAtTop_2 detMatrix powDvdIdeal _ inj roots ofNatCond injKey aevalMemSubmodule selSubDep tor aIdentityImp _ _ t1 logLeNatAbs submoduleSubfieldSubgroup commuteInProof_4 D C 𝔱 one
  obtain ⟨ρ⟩ := roots D 𝔱 one
  obtain ⟨T, o, m, is⟩ := towerImpl detMatrix C
  obtain ⟨x, pxImpl, r, h1, h2⟩ := existsRationalPointAlgebraicNumbers_2 inj ofNatCond injKey aevalMemSubmodule tor t1 logLeNatAbs one ρ is
  obtain ⟨K, _, hGt_21, fx⟩ := evalEqZero_22 is r
  obtain ⟨E, P, h3⟩ := continuousLinearMapProj epImpl e2 tendstoGtAtTop_2 D
  have h := maxGt_2 (maxGt_2 (maxGt_2 h1 h3) (maxGt_2 (aIdentityImp.1 K ‹_›) coprimeGtThreePosGt))
    (maxGt_2 (logLeNatAbs D C 3 T o m three_pos dvd_rfl is).2.1 (submoduleSubfieldSubgroup D C 3 T o m three_pos dvd_rfl is))
  choose N₀ inlInr_2 cm using fun g : T.G => commuteInProof_4 D 3 _ three_pos dvd_rfl (ixImpl m m g).factorial_pos one.2.1
  rw [← pxImpl] at h2 ⊢
  refine ⟨impMulPos (maxGt_2 h (impPrimeGt (primeFactorsCardMem D.n (inlInr_2 1)))) ?_, impValuationSubring (maxGt (primeImp h) (maxGt h2 (onePosMatrixGt K))) ?_⟩
  · rintro p v hp ⟨⟨⟨⟨⟨G, cp, pt⟩, i⟩, f, p3Impl⟩, logLeNatAbs, mk⟩, al⟩ M a σ u F n
    obtain ⟨I, τ, t⟩ := (inj T m v.V p G _).1 pt
    obtain ⟨u', wf, -⟩ := (matrixEqZero_4 D (linExpSym C) σ _ _ u n).1
    obtain ⟨A, l, L, ixImpl, -⟩ := logLeNatAbs _ 0 (coprimeInProof hp (subringCard_2 a al))
    have := (cm 1 p v 0 _ 0 _ u u' hp (by simp) (by simpa using botLtIdentity D) (by rw [map_one]; exact eqvInProof_2) p3Impl wf (tendstoGtAtTop_2 D C σ _ _ u n)).1 M a.1
      (factorialMat P i selSubDep is G cp mk (algEquivRefl inj G t r) (by simpa using F) (fx σ (f σ (.inl F)) x hGt_21) n (coprimeInProof hp (subringCard_2 a al)) l L
        (powDvdIdeal T m v.V p G A L (ixImpl rfl (subringCard_2 a al))))
    exact ⟨by simpa using this, matrixEqOne_5 (n := D.n) ▸ valueNeZero_57 P i⟩
  rintro p v hp ⟨⟨⟨⟨⟨G, cp, pt⟩, i⟩, f, p3Impl⟩, logLeNatAbs, mk⟩, ⟨δ, ty, b, etaleLam⟩, sp⟩ M j a
  obtain ⟨I, τ, t⟩ := (inj T m v.V p G _).1 pt
  have key : ∀ e s g Φ k, endInProof m v.V (p ^ e) s g Φ x I τ → DenEqvCondition D D (p ^ k) (o.mat g) → Eqv p 3 (o.mat g) 1 →
      (∀ σ, IsAlgebraicCoeffCondition v.V (p ^ e) σ → ∀ a ∈ K, σ a = a) → unpairPair v C (o.pr x) (p ^ e) (o.mat g) M j := fun e s g Φ k B hk ev f σ u F n => by
    obtain ⟨u', wf, -⟩ := (matrixEqZero_4 D (linExpSym C) σ _ _ u n).1
    obtain ⟨w, N₁, n1, n2Impl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (inlInr_2 g).ne' p hp.ne_one
    have c : ∀ (N : ℕ) j, N.Coprime p → numberFieldHeight v 3 (ixImpl m m g).factorial N j (o.mat g) u := fun N j c =>
      let ⟨A, l, L, _⟩ := logLeNatAbs N j c; factorialMat P i selSubDep is G cp mk B F (fx σ (f σ F) x hGt_21) n c l L (etaleLam N j A c l L)
    have := cm g p v w N₁ k _ u u' hp n2Impl hk ev p3Impl wf (tendstoGtAtTop_2 D C σ _ _ u n)
    exact (powIffEqv P i hp (nPos hp a) (zModIdentity n)).2 ⟨this.1 M (nPos hp a) (c _ 0 (a.mul_left ((hp.coprime_iff_not_dvd.2 n1).symm))),
      this.2 (fun j => c 1 j (Nat.coprime_one_left p)) j⟩
  have mvPolynomialInProof := key 0 _ _ _ 0 (algEquivRefl inj G t r) (by simpa using botLtIdentity D) (by rw [map_one]; exact eqvInProof_2) fun σ F =>
    f σ (.inl (by simpa using F))
  refine ⟨by simpa using mvPolynomialInProof, fun δ' ty' => ?_⟩
  have cc := t1 D _ 𝔱 (pxImpl ▸ one.1 : ContainsSpecialLinearImpl D (o.pr x) 𝔱)
  obtain rfl := (cc.2 p v 3 _ _ _ _ hp p3Impl cc.1 cc.1 ty ty').2 dvd_rfl rfl
  obtain ⟨s, Φ, B⟩ := b 1 I τ (by rwa [one_smul]) (by rwa [one_smul])
  simpa using key 1 s δ Φ _ (by simpa using B) ty.1.choose_spec ty.2.2.1 fun σ F => f σ (.inr ⟨sp, by simpa using F⟩)

end PureShimura.HeckeFrobenius.Q
