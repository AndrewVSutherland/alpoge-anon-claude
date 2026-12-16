import P.IntegralShimuraModels.MaximalSpecialFiniteness.IsHomogeneousAevalCondition
import P.IntegralShimuraModels.MaximalSpecialFiniteness.InjectivePolynomial
import P.IntegralShimuraModels.MaximalSpecialFiniteness.SubgroupEquiv

set_option autoImplicit false
noncomputable section
namespace PureShimura.NumberFieldValuationCondition_2.CommuteFourTheory
open Matrix PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof PureShimura.IntegralExpansions PureShimura.HeckeFrobenius PureShimura.HeckeFrobenius.hInlGt
open matrixInProof_3 (valuationSubringInProof DenEqvCondition DimFinrankCondition ActValidCondition MvPolynomialIsHomogeneousCondition_4)

variable {D : Dt} {p M N : ℕ} {v : valuationSubringInProof p} {V : ValuationSubring ℂ} {T : subgroupInProof} {m : T.AlgebraicNumbersMatrixIntermediate} {𝔱 : CoeffConstantZeroCondition D.n}
theorem coprimeInProof {n : ℕ} (hp : p.Prime) (h : N ∈ ActValidCondition n p) : N.Coprime p :=
  ((Nat.Prime.coprime_iff_not_dvd hp).2 fun k => h.2 p hp k (Dvd.intro _ rfl)).symm
theorem submoduleSpanMono_2 {ι : Type} (b : Module.Basis ι ℂ (MatrixMvPolynomialCondition D.n ℂ)) {h} (a : h ∈ integralBound 𝔱) (k : ∀ i, ∃ l : ℤ, ad D.L ℂ h *ᵥ b i = (l : ℂ) • b i) :
    Cc 𝔱 h := ⟨Submodule.span_mono (by rintro _ ⟨x, r, rfl⟩; exact ⟨_, Submodule.subset_span ⟨x, r, rfl⟩, rfl⟩) a, fun x l x0 q => by
  classical
  choose χ k using k
  obtain ⟨i, n⟩ := not_forall.1 (mt b.forall_coord_eq_zero_iff.1 x0)
  have := LinearMap.congr_fun (b.ext (f₁ := b.coord i ∘ₗ (ad D.L ℂ h).mulVecLin) (f₂ := (χ i : ℂ) • b.coord i) fun s => by
    by_cases z : s = i <;> simp [k, z]) x
  rw [LinearMap.comp_apply, mulVecLin_apply, q, map_smul] at this
  exact ⟨χ i, mul_right_cancel₀ n this⟩⟩
theorem existsFractionRingAlgebraMap {A : Type} [CommRing A] (I : Ideal A) [I.IsPrime] : ∃ (κ : Type) (_ : Field κ) (r : A →+* κ),
    (∀ a, r a = 0 ↔ a ∈ I) ∧ ∀ b, ∃ a a', b = r a / r a' := by
  refine ⟨FractionRing (A ⧸ I), inferInstance, (algebraMap (A ⧸ I) _).comp (Ideal.Quotient.mk I), fun a =>
    (map_eq_zero_iff (algebraMap (A ⧸ I) _) (IsFractionRing.injective (A ⧸ I) _)).trans Ideal.Quotient.eq_zero_iff_mem, fun b => ?_⟩
  obtain ⟨a, a', -, rfl⟩ := IsFractionRing.div_surjective (A ⧸ I) b
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a'
  exact ⟨a, a', rfl⟩
theorem existsHaveIAdjoinMembership (G : TwoFamGenSymData m V p) : ∃ (κ : Type) (_ : Field κ) (r : m.A V ⊤ →+* κ), mvPowerSeries r :=
  let ⟨_, _, _, _, _, h⟩ := G; haveI := h.adjoinMembership_2; existsFractionRingAlgebraMap (m.aevalIdentity_2 V ⊤)
theorem matrixMapApply {h δ} (k : M ∣ N) (t : DimFinrankCondition v 𝔱 N h δ) : DimFinrankCondition v 𝔱 M h δ := by
  obtain ⟨c, rfl⟩ := k
  obtain ⟨a, b, ⟨j, A, e⟩, f⟩ := t
  exact ⟨a, b, ⟨j, (c : ℤ) • A, e.trans (Matrix.ext fun i j => by
    simp only [map_apply, Matrix.smul_apply, smul_eq_mul, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, mul_assoc])⟩, f⟩
theorem onePosMatrixGt (K : dualNumber) [f : FiniteDimensional ℚ K] : FiniteDimensionalValuationSubring fun p v => InjInjectivePadicValNatData K v.V p := ⟨K, f, 1, one_pos, fun _ _ _ _ _ _ s => s⟩
theorem botLtIdentity (D : Dt) : DenEqvCondition D D 1 1 := by
  have h : D.Hom D 1 := ⟨fun x => by simp, fun y h => by rwa [Matrix.map_one _ (by simp) (by simp), one_mulVec]⟩
  exact ⟨one_pos, h, 1, h, mul_one _, mul_one _, fun i j => by constructor <;> (rw [one_apply]; split_ifs <;> simp)⟩

theorem inlLeExp (ofNatCond : logHeightDistinct) (nb : mulIdentityEqMatrix) (ta : SubringMvPolynomialCondition_4) (div : SubalgebraIsTranscendenceBasis) (tor : TorsionPointsIsOfFinAddOrder) (gp : IsHomogeneousAevalCondition) (den : IsAlgClosedMvPolynomialCondition_2) (colIdentityIntegrableGt : CoprimeSubalgebraConditionCondition_2) (adjoinIffDetMatrix : ElimMvPolynomialCondition)
    (powDvdIdeal : HeckeFrobenius.MBImpl.ForAllDataIsLocalRingCondition) : DynamicalSettingImpl := by
  intro D 𝔱 ρ C M T o m on M0 M3Impl is
  obtain ⟨K, d, x, _, d0, pxImpl, tendstoGtAtTop, h⟩ := ofNatCond D 𝔱 ρ C M T o m on M0 M3Impl is
  have r' : m.RationalPointInProof AlgebraicNumbersImpl x := fun i => mem_algebraicClosure_iff.2 ((Algebra.IsAlgebraic.isAlgebraic (⟨_, tendstoGtAtTop i⟩ : K)).algHom K.val)
  obtain ⟨_, -, ta⟩ := ta D 𝔱 ρ C M T o m on M0 M3Impl is x pxImpl
  refine impValuationSubring (gp D 𝔱 ρ C M T o m on M0 M3Impl is) fun r _ hr gp => impValuationSubring (maxGt (maxGt (onePosMatrixGt K)
    (tor D _ 𝔱 (M * d) on.1 (Nat.mul_pos M0 d0))) (maxGt (powGt_6 D.n hr.pos) (maxGt (maxGt (maxGt (impPrimeGt_2 h)
      (impPrimeGt_2 (nb D 𝔱 ρ M M0 M3Impl on.2.1))) (impPrime gp)) (maxGt (impPrime (colIdentityIntegrableGt D C M T o m M0 M3Impl is)) (impPrime (adjoinIffDetMatrix D C M T o m M0 M3Impl is).2))))) ?_
  rintro p v hp ⟨⟨sp, tr⟩, al, ⟨⟨⟨G, cp, pt, n1, h⟩, nb⟩, gp⟩, mvPolynomialIff, -, colIdentity, -⟩ Δ y grImpl pyImpl pt'
  have w : ∀ s i, ∃ l : ℤ, ad D.L ℂ (ρ.e (s, 1)) *ᵥ ρ.e i = (l : ℂ) • ρ.e i := fun s i =>
    ⟨if s = i.1 then 1 - i.2.1 else 0, by rw [ρ.wt]; split_ifs <;> simp⟩
  choose δ' h' using fun j : Fin T.n => tr _ (submoduleSpanMono_2 ρ.e (ρ.tor (ρ.J (j.cast o.can.2))) (w _))
  choose δ e using fun j => (o.inj.2 (δ' j)).2 ⟨_, (h' j).1.choose_spec⟩
  obtain rfl := funext e
  obtain ⟨κ, _, r₀, R⟩ := existsHaveIAdjoinMembership G
  obtain ⟨s, Φ, φ, f, -⟩ := h sp v.lt κ r₀ δ R h'
  have ixImpl : ∀ j, ixImpl m m (δ j)⁻¹ ≤ p + 1 := fun j => (ValuationAlgebraMapCondition.mulMembership hp (n1 (ρ.J (j.cast o.can.2)))).1 _ (by
    simpa only [Set.mem_preimage, one_mul, mul_one] using (nb _).2 v.lt 1 1 1 _ p.coprime_one_left (botLtIdentity D) (mul_one _)
      (Commute.one_left _) (matrixMapApply (by simp) (h' j)))
  have cr : ∀ j, addSubgroupInProof_2 m m v.V p (s j) (δ j) (Φ j) := fun j => by
    obtain ⟨t, l, l1, l2Impl, expLeNorm, -⟩ := ta (δ j) (h' j).2.1
    obtain ⟨i, z⟩ := valueNeZero_12 m (δ j • x)
    have q := renameEqAeval (m := m) t (δ j • x) i
    have q' := renameEqAeval (m := m) (s j) (δ j • x) i
    rw [expLeNorm] at q
    rw [(f.fix.2 j).1, q] at q'
    have lv : ∀ i, v.V.valuation (l (ρ.J i)) = if i = j.cast o.can.2 then v.V.valuation p else 1 := fun i => by
      have := (h' j).2.2.2 _ (if i = j.cast o.can.2 then 1 else 0) _ (ρ.e.ne_zero (ρ.J i, 0)) (by
        rw [ρ.wt]; simp [eq_comm]) (l1 _)
      split_ifs at this ⊢ <;> simpa using this
    refine ⟨⟨o.can.1, G, G, cp⟩, ⟨(f.pf j).pb, ?_⟩, ixImpl j⟩
    rw [← mul_right_cancel₀ z q']
    refine ⟨?_, by simpa [lv] using congrArg v.V.valuation l2Impl⟩
    rw [eq_div_of_mul_eq z q.symm, ← inv_inv (δ j), ← smulInvSmulMulIdentityEq]
    exact div_mem (r' _) (totalDegreeEqAeval r' _)
  obtain ⟨Δ', le, 𝒦, 𝒥, g, l⟩ := gp δ Δ grImpl fun j => ⟨matrixMapApply (dvd_mul_right M d) (h' j),
    div T m m v.V p _ _ _ x (cr j) ⟨pt, (f.fix.2 j).1.symm ▸ pt⟩⟩
  have totalDegreeIffEval := den T m m v.V p κ κ r₀ r₀ G G R R cp x s δ Φ φ Δ' 𝒦 𝒥 f r' (fun η a => by
    obtain ⟨j, k⟩ := ((grImpl η).1 (le a)).1
    refine mvPolynomialIff (fun _ α c k ⟨_, i⟩ => ?_) _ (coprimeInProof hp (al j)) (.inl (al j)) η k η (Subgroup.mem_zpowers η)
    obtain ⟨x', e⟩ : matrixInProof_3.algebraicIndependentEqZero α c ∈ Set.range o.pr := o.im.1.ge (k.2.1.2 c i.1)
    exact e ▸ (colIdentity x').2 (existsValuationSubringAlgebraMap cp x')) g ixImpl fun j => ⟨(l j).1, powDvdIdeal T m v.V p G _ (l j).1 (l j).2⟩
  obtain ⟨t, rfl⟩ := (o.im.2 x y).1 (pxImpl.trans pyImpl.symm)
  refine fun a va => totalDegreeIffEval a fun η k u u1 => ?_
  have := va η (le k) (u * t⁻¹) (by simp [u1, valuationEqOne_20 pt pt'])
  rwa [T.mvPolynomialNeAeval, mul_smul, inv_smul_smul] at this

end PureShimura.NumberFieldValuationCondition_2.CommuteFourTheory
