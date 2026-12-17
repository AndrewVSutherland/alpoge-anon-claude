import P.PureShimuraBounds.CongruenceSpans.WithReducibleMaxLtIff
import P.IntegralShimuraModels.MaximalSpecialFiniteness.DetMatrixMatrixMembership

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.HeckeFrobenius.Q
open Matrix PureShimura.L PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof
open PureShimura.AdelicGaloisAction.ShimuraDatumOperations (mulIdentity_7 injectiveInProof_5)
open PureShimura.AdelicGaloisAction (PrimrecConstCondition isAlgebraicIff mapMatrixIdentity_8 expSym_3 isSymmInProof expSym_2 expSym_5 expSym_4 linExpSym matrixEqZero_4 subMembershipLePow)
open PureShimura.matrixInProof_3 (valuationSubringInProof DenEqvCondition Eqv subalgebraMvPolynomial DimFinrankCondition ContainsSpecialLinearImpl idealEqFinrank algebraicIndependentEqZero mvPolynomialInProof_3 ActValidCondition MvPolynomialIsHomogeneousCondition_4 submoduleAddSubmonoid)
variable {D : Dt} {p d M N j n : ℕ} {v : valuationSubringInProof p} {V : ValuationSubring ℂ}
theorem elimGt_9 {ℱ : ℕ → ℕ} (epImpl : GaloisActionOnPoints.IsAlgebraicSubringCondition_2) (e2 : GaloisActionOnPoints.OfRealCondition) (tendstoGtAtTop_2 : AdelicGaloisAction.ExpSymSubgroupCondition) (en : PureShimuraBounds.M.IsAlgebraicSubringCondition_2 ℱ) {D : Dt} {R₀} (s₀ : PureShimuraBounds.mvPowerSeries_3 D R₀) : ∃ E, diagonalFMembership D E ∧ PureShimuraBounds.M.Bp (ℱ R₀) fun _ v => elimInProof_6 v E := by
  obtain ⟨e, subIdentity_4, al, cm, -⟩ := epImpl D
  obtain ⟨sq, singleIdentity, -⟩ := e2 D e subIdentity_4
  let r := Complex.ofRealHom.mapMatrix (m := Fin D.n)
  have polynomialEqMvPolynomial : ∀ y, r e *ᵥ comapIdentity y = comapIdentity (e *ᵥ y) := fun y => funext fun i => (Complex.ofRealHom.map_mulVec e y i).symm
  replace singleIdentity : ∀ x, r e * ad D.L ℂ x = ad D.L ℂ (r e *ᵥ x) ∧ ad D.L ℂ x * r e = ad D.L ℂ (r e *ᵥ x) := singleIdentity
  obtain ⟨k, a, Z, a1, z1Impl, z2Impl⟩ := (en D R₀ e s₀ subIdentity_4).2
  replace z2Impl : r e = ∑ i, a i • idealEqFinrank (isAlgebraicIff (Z i)) := z2Impl
  refine ⟨1 - r e, ⟨fun x => ?_, by rw [sub_mul, one_mul, mul_sub, mul_one, ← map_mul, sq, sub_self, sub_zero], fun d α h => ?_⟩,
    PureShimuraBounds.M.impMulPos (PureShimuraBounds.M.ofFiniteProdPosGt fun i => PureShimuraBounds.M.isFractionRingIsAlgebraicIffMem_2 (a1 i)) fun p v _ h => ⟨sub_mem (one_mem _) (by
      rw [z2Impl]; exact sum_mem fun i _ => subringIff_9.2 fun s t => mul_mem (h i) (subringIff_9.1 (subringMembership_33 _) s t)), fun C σ y y' u j N m inlInr_2 c => ?_⟩⟩
  · rw [sub_mulVec, one_mulVec, sub_eq_self]
    refine ⟨fun h => xEqZero_2 D.mem (Matrix.ext_of_mulVec_single fun i => ?_), fun h y t => by
      rw [Dt.ofRealIdentity_2, ← subIdentity_4.1 y t, ← polynomialEqMvPolynomial, ← (singleIdentity _).2, ← mulVec_mulVec, h, mulVec_zero]⟩
    rw [← (singleIdentity x).2, ← mulVec_mulVec, show (Pi.single i 1 : MatrixMvPolynomialCondition D.n ℂ) = comapIdentity (Pi.single i 1) from
      funext fun s => by simp [comapIdentity, Pi.single_apply, apply_ite], polynomialEqMvPolynomial, zero_mulVec]
    refine Submodule.span_induction (p := fun w _ => ad D.L ℂ x *ᵥ comapIdentity w = 0) (fun y t => by rw [mulVecDotProductEq, neg_eq_zero]; exact h y t)
      (by rw [show comapIdentity 0 = 0 from funext fun _ => Complex.ofReal_zero, mulVec_zero]) (fun w w' _ _ a b => by
        rw [show comapIdentity (w + w') = comapIdentity w + comapIdentity w' from funext fun _ => Complex.ofReal_add _ _, mulVec_add, a, b, add_zero]) (fun c w _ a => by
        rw [show comapIdentity (c • w) = (c : ℂ) • comapIdentity w from funext fun _ => Complex.ofReal_mul _ _, mulVec_smul, a, smul_zero]) (subIdentity_4.2 _).1
  · obtain ⟨β, -, -, b⟩ := mulIdentity_101 h
    have := congrArg r (cm (matrixInProof_4 α) ⟨⟨isUnit_det_of_right_inverse ((mulIdentity_4 α β).symm.trans (by rw [b]; exact matrixEqOne)),
      mapMatrixInProof (Rat.castHom ℝ) h.2.1.1⟩, h.2.1.2⟩)
    rw [map_mul, map_mul, show r (matrixInProof_4 α) = idealEqFinrank α from Matrix.ext fun i j => Complex.ofReal_ratCast _] at this
    rw [mul_sub, sub_mul, this, mul_one, one_mul]
  · rw [mul_sub, sub_mul, mul_one, one_mul, sub_sub_sub_cancel_left, z2Impl, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_induction _ (TrdegOverCondition v j) (fun _ _ => TrdegOverCondition.add) zeroMemExpSym fun i _ => ((subringMembershipSubIdentity (expSym_4 c (isSymmInProof
      (tendstoGtAtTop_2 D C σ y y' u m _ (z1Impl i) N inlInr_2)))).submatrixIdentity (B := a i • 1) (subringIff_9.2 fun s t => mul_mem (h i) (subringIff_9.1 (one_mem _) s t))).subringLinearMap ?_
    rw [mulIdentity_7, mulIdentity_7, castEqMatrix, castEqMatrix, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, one_mul, smul_sub]
end PureShimura.HeckeFrobenius.Q
namespace PureShimura.HeckeFrobenius.Q
open Matrix PureShimura.L PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof PureShimura.GradedRingModels.subgroupInProof.AlgebraicNumbersMatrixIntermediate PureShimura.IntegralExpansions
open PureShimura.HeckeFrobenius.P hiding mvPolynomialInProof_3
open PureShimura.AdelicGaloisAction.ShimuraDatumOperations (mulIdentity_7 injectiveInProof_5)
open PureShimura.AdelicGaloisAction (PrimrecConstCondition isAlgebraicIff mapMatrixIdentity_8 expSym_3 isSymmInProof expSym_2 expSym_5 expSym_4 linExpSym matrixEqZero_4 subMembershipLePow)
open PureShimura.matrixInProof_3 (valuationSubringInProof DenEqvCondition Eqv subalgebraMvPolynomial DimFinrankCondition ContainsSpecialLinearImpl idealEqFinrank algebraicIndependentEqZero mvPolynomialInProof_3 ActValidCondition MvPolynomialIsHomogeneousCondition_4 submoduleAddSubmonoid)
variable {D : Dt} {p d M N j e : ℕ} {v : valuationSubringInProof p} {V : ValuationSubring ℂ} {C : D.BaseBaseIsAlgebraicYData} {T : subgroupInProof} {o : SubgroupMatRangeMatData T D} {m : T.AlgebraicNumbersMatrixIntermediate} {g g' : T.G}
  {γ γ' : memPts D.n} {A : Subgroup T.G} {x x' : T.X} {σ : ℂ ≃+* ℂ} {u : ℕ → FlipCondition D.n ℤ} {E : FlipCondition D.n ℂ} {c y y' : MatrixMvPolynomialCondition D.n ℝ} {𝔱 : CoeffConstantZeroCondition D.n}
theorem adjoinIffMatrix {S R} (z₀ : PureShimuraBounds.M.Z S R o C 3 m) (σ : ℂ ≃+* ℂ) (f : ∀ a ∈ PureShimuraBounds.M.existsSingle_2 R, σ a = a) (x' : T.X) (k : m.RationalPointInProof (PureShimuraBounds.M.existsSingle_2 R) x') : RationalPointAlgebraicNumbers_4 C o m x' σ :=
  ⟨fun i => f _ (k i), fun y y' u n => by
    simpa only [ClosedAppSubAppData, adjoinIff, Matrix.one_mul, Matrix.mul_one] using z₀.dimEqDim σ y y' u f n (C.wf _ _ _ _ n).2.2.1⟩
theorem existsElimMat {ℱ : ℕ → ℕ} {S : EvenAevalIdentityValuationData} (equivFinInProof : PureShimuraBounds.submoduleCompletion ℱ) (inj : ValuationSubringAevalCondition) (injKey : ProConditionFamCondition) (aevalMemSubmodule : StarCastGtCondition) (t1 : ContainsSpecialLinearComapIdentity) (ofNatCond : PureShimuraBounds.M.logHeightDistinct ℱ S) (tor : PureShimuraBounds.M.TorsionPointsIsOfFinAddOrder ℱ) (logLeNatAbs : PureShimuraBounds.M.SubmoduleCompletionCoprimeCondition ℱ S) {ρ : SubmoduleMatrixCondition D 𝔱} {R}
    (submoduleInProof_2 : PureShimuraBounds.M.ValuationSubringOverCondition ρ R) (z₀ : PureShimuraBounds.M.Z S R o C 3 m) : ∃ x, o.pr x = D.y₀ ∧ PureShimuraBounds.M.elimInProof_4 m (ℱ R) x ∧ (PureShimuraBounds.M.Bp (ℱ R) fun p v => TwoFamGenSymData m v.V p ∧ m.DifferentiableExpCondition_2 v.V ∧ m.Pt v.V x) ∧
      PureShimuraBounds.M.BsImpl (ℱ (ℱ (ℱ R))) fun p v => ∃ δ, PrimrecPrimrecRelCondition v D.y₀ 𝔱 (o.mat δ) ∧ (∀ (t : ℂˣ) I τ, OverValuationCondition m v.V (t • x) I τ → m.RationalPointInProof AlgebraicNumbersImpl (t • x) →
        ∃ s Φ, endInProof m v.V p s δ Φ (t • x) I τ) ∧ ∀ (N : ℕ) j A, N.Coprime p → SubalgebraCondition_5 v o (3 * N) j A → subringInProof m A → m.Et v.V A := by
  have one := submoduleInProof_2.1
  have := equivFinInProof.subMemSubmodule z₀.sd.1
  obtain ⟨d, x, _, d0, pxImpl, xs, h⟩ := ofNatCond D 𝔱 ρ C 3 T o m R submoduleInProof_2 z₀
  have r' := xs.totalDegreeEqAeval
  refine ⟨x, pxImpl, xs, PureShimuraBounds.M.impMulPos (PureShimuraBounds.M.impPrimeGt h) fun _ _ _ a => ⟨a.1, a.2.1, a.2.2.1⟩, PureShimuraBounds.M.impValuationSubring (PureShimuraBounds.M.maxGt (PureShimuraBounds.M.maxGt (PureShimuraBounds.M.onePosMatrixGt (ℱ R))
    (tor D _ 𝔱 (3 * d) (ℱ (ℱ R)) (submoduleInProof_2.factorialBoundIdentity z₀.sd).up (by positivity) (equivFinInProof.mul _))) (PureShimuraBounds.M.primeImp (PureShimuraBounds.M.maxGt_2 (PureShimuraBounds.M.maxGt_2 (PureShimuraBounds.M.impPrimeGt h) PureShimuraBounds.M.coprimeGtThreePosGt)
      ((logLeNatAbs D C 3 T o m R z₀).2.2 _ 𝔱 (submoduleInProof_2.factorialBoundIdentity z₀.sd))))) ?_⟩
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
theorem elimEquivFin_8 {ℱ : ℕ → ℕ} {S : EvenAevalIdentityValuationData} (equivFinInProof : PureShimuraBounds.submoduleCompletion ℱ) (epImpl : GaloisActionOnPoints.IsAlgebraicSubringCondition_2) (e2 : GaloisActionOnPoints.OfRealCondition) (tendstoGtAtTop_2 : AdelicGaloisAction.ExpSymSubgroupCondition) (powDvdIdeal : MBImpl.ForAllDataIsLocalRingCondition) (inj : ValuationSubringAevalCondition) (injKey : ProConditionFamCondition) (aevalMemSubmodule : StarCastGtCondition) (selSubDep : TopCanonicalHeightsCondition) (t1 : ContainsSpecialLinearComapIdentity)
    (commuteInProof_4 : SubringValuationPrimesCondition) (en : PureShimuraBounds.M.IsAlgebraicSubringCondition_2 ℱ) (detMatrix : PureShimuraBounds.M.SubgroupMvPolynomialCondition ℱ S) (roots : PureShimuraBounds.M.PolynomialSubringCondition ℱ) (ofNatCond : PureShimuraBounds.M.logHeightDistinct ℱ S) (tor : PureShimuraBounds.M.TorsionPointsIsOfFinAddOrder ℱ) (aIdentityImp : PureShimuraBounds.M.ContainsSpecialLinearExistsSingle ℱ) (logLeNatAbs : PureShimuraBounds.M.SubmoduleCompletionCoprimeCondition ℱ S)
    (submoduleSubfieldSubgroup : PureShimuraBounds.M.ExpSymCoprimeCondition ℱ S) (cn : PureShimuraBounds.M.SubringValuationPrimesCondition ℱ) : PureShimuraBounds.M.OneSubringCondition (PureShimuraBounds.casesZero ℱ) S := by
  intro D C 𝔱 R one e₀ elimInProof_5
  have := equivFinInProof.subMemSubmodule elimInProof_5.1.1
  have := elimInProof_5.1.2.1.1
  obtain ⟨ρ, submoduleInProof_2⟩ := roots D 𝔱 R one elimInProof_5
  obtain ⟨T, o, m, z₀⟩ := detMatrix.mapDomainEqDegree e₀ elimInProof_5.1 PureShimuraBounds.M.subringInProof_30
  have is := z₀.is
  obtain ⟨x, pxImpl, xs, h1, h2⟩ := existsElimMat equivFinInProof inj injKey aevalMemSubmodule t1 ofNatCond tor logLeNatAbs submoduleInProof_2 z₀
  have r := xs.totalDegreeEqAeval
  have hGt_21 : m.RationalPointInProof (PureShimuraBounds.M.existsSingle_2 (ℱ (ℱ R))) x := xs.cardFactorial
  have fx := adjoinIffMatrix (R := (ℱ (ℱ R))) z₀.up
  obtain ⟨E, P, h3⟩ := elimGt_9 epImpl e2 tendstoGtAtTop_2 en elimInProof_5.1
  have h := PureShimuraBounds.M.maxGt_2 (PureShimuraBounds.M.maxGt_2 (PureShimuraBounds.M.maxGt_2 h1 h3) (PureShimuraBounds.M.maxGt_2 (aIdentityImp.rangeIdentity_2 (ℱ (ℱ R))) PureShimuraBounds.M.coprimeGtThreePosGt)) (PureShimuraBounds.M.maxGt_2 (logLeNatAbs D C 3 T o m _ z₀).2.1 (submoduleSubfieldSubgroup D C 3 T o m _ z₀))
  choose N₀ inlInr_2 cm using fun g : T.G => commuteInProof_4 D 3 _ three_pos dvd_rfl (ixImpl m m g).factorial_pos one.2.1
  obtain ⟨N₁, _, submoduleMatrix, c1⟩ := cn D 3 R elimInProof_5.1 PureShimuraBounds.M.subringInProof_30 one.2.1
  have i1Impl : (ixImpl m m 1).factorial = 1 := by
    rw [ixImpl, map_one, show m.Γ.comap (1 : MulAut T.G).toMonoidHom = m.Γ from rfl, Subgroup.relIndex_self]; rfl
  rw [← pxImpl] at h2 ⊢
  refine ⟨PureShimuraBounds.M.impMulPos (PureShimuraBounds.M.maxGt_2 h (PureShimuraBounds.M.impPrimeGt (PureShimuraBounds.M.primeFactorsCardMem equivFinInProof (ℱ R) D.n submoduleMatrix))) ?_, PureShimuraBounds.M.impValuationSubring (PureShimuraBounds.M.maxGt (PureShimuraBounds.M.primeImp h) (PureShimuraBounds.M.maxGt h2 (PureShimuraBounds.M.onePosMatrixGt (ℱ (ℱ R))))) ?_⟩
  · rintro p v hp ⟨⟨⟨⟨⟨G, cp, pt⟩, i⟩, f, p3Impl⟩, logLeNatAbs, mk⟩, al⟩ M a σ u F n
    obtain ⟨I, τ, t⟩ := (inj T m v.V p G _).1 pt
    obtain ⟨u', wf, -⟩ := (matrixEqZero_4 D (linExpSym C) σ _ _ u n).1
    obtain ⟨A, l, L, ixImpl, -⟩ := logLeNatAbs _ 0 (coprimeInProof hp (subringCard_2 a al))
    have := (c1 p v 0 _ 0 _ u u' hp (by simp) (by simpa using botLtIdentity D) (by rw [map_one]; exact eqvInProof_2) p3Impl wf (tendstoGtAtTop_2 D C σ _ _ u n)).1 M a.1
      (i1Impl.subst (motive := fun e => numberFieldHeight v 3 e (M * N₁) 0 (o.mat 1) u) <| factorialMat P i selSubDep is G cp mk (algEquivRefl inj G t r) (by simpa using F) (fx σ (f σ (.inl F)) x hGt_21) n (coprimeInProof hp (subringCard_2 a al)) l L
        (powDvdIdeal T m v.V p G A L (ixImpl rfl (subringCard_2 a al))))
    exact ⟨by simpa using this, matrixEqOne_5 (n := D.n) ▸ valueNeZero_57 P i⟩
  rintro p v hp ⟨⟨⟨⟨⟨G, cp, pt⟩, i⟩, f, p3Impl⟩, logLeNatAbs, mk⟩, ⟨δ, ty, b, etaleLam⟩, sp⟩ M j a
  obtain ⟨I, τ, t⟩ := (inj T m v.V p G _).1 pt
  have key : ∀ e s g Φ k, endInProof m v.V (p ^ e) s g Φ x I τ → DenEqvCondition D D (p ^ k) (o.mat g) → Eqv p 3 (o.mat g) 1 →
      (∀ σ, IsAlgebraicCoeffCondition v.V (p ^ e) σ → ∀ a ∈ PureShimuraBounds.M.existsSingle_2 (ℱ (ℱ R)), σ a = a) → unpairPair v C (o.pr x) (p ^ e) (o.mat g) M j := fun e s g Φ k B hk ev f σ u F n => by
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
namespace PureShimura.HeckeFrobenius.Q
open Matrix PureShimura.L PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof PureShimura.GradedRingModels.subgroupInProof.AlgebraicNumbersMatrixIntermediate PureShimura.IntegralExpansions
open PureShimura.HeckeFrobenius.P hiding mvPolynomialInProof_3
open PureShimura.AdelicGaloisAction.ShimuraDatumOperations (mulIdentity_7 injectiveInProof_5)
open PureShimura.AdelicGaloisAction (PrimrecConstCondition isAlgebraicIff mapMatrixIdentity_8 expSym_3 isSymmInProof expSym_2 expSym_5 expSym_4 linExpSym matrixEqZero_4 subMembershipLePow)
open PureShimura.matrixInProof_3 (valuationSubringInProof DenEqvCondition Eqv subalgebraMvPolynomial DimFinrankCondition ContainsSpecialLinearImpl idealEqFinrank algebraicIndependentEqZero mvPolynomialInProof_3 ActValidCondition MvPolynomialIsHomogeneousCondition_4 submoduleAddSubmonoid)
variable {D : Dt} {p d M N j e : ℕ} {v : valuationSubringInProof p} {V : ValuationSubring ℂ} {C : D.BaseBaseIsAlgebraicYData} {T : subgroupInProof} {o : SubgroupMatRangeMatData T D} {m : T.AlgebraicNumbersMatrixIntermediate} {g g' : T.G}
  {γ γ' : memPts D.n} {A : Subgroup T.G} {x x' : T.X} {σ : ℂ ≃+* ℂ} {u : ℕ → FlipCondition D.n ℤ} {E : FlipCondition D.n ℂ} {c y y' : MatrixMvPolynomialCondition D.n ℝ} {𝔱 : CoeffConstantZeroCondition D.n}
open PureShimura.matrixInProof_3 (HasDerivAtCondition ValuationSubringIdealCondition lamInProof IntermediateFieldIsAlgebraic)
theorem subringGt_15 {ℱ : ℕ → ℕ} {S : EvenAevalIdentityValuationData} (equivFinInProof : PureShimuraBounds.submoduleCompletion ℱ) (epImpl : GaloisActionOnPoints.IsAlgebraicSubringCondition_2) (e2 : GaloisActionOnPoints.OfRealCondition) (tendstoGtAtTop_2 : AdelicGaloisAction.ExpSymSubgroupCondition) (en : PureShimuraBounds.M.IsAlgebraicSubringCondition_2 ℱ) (factorialBoundIdentity : PureShimuraBounds.M.ElimMvPolynomialCondition ℱ S) (logLeNatAbs : PureShimuraBounds.M.SubmoduleCompletionCoprimeCondition ℱ S) (mk : PureShimuraBounds.M.ExpSymCoprimeCondition ℱ S) {R}
    (z₀ : PureShimuraBounds.M.Z S R o C 3 m) : ∃ E, PureShimuraBounds.M.Bp (ℱ R) fun _ v => subringInProof_10 C o m E v := by
  obtain ⟨-, -, is, _, _⟩ := z₀.toLexIdentity
  have := equivFinInProof.subMemSubmodule z₀.sd.1
  obtain ⟨E, P, h⟩ := elimGt_9 epImpl e2 tendstoGtAtTop_2 en z₀.sd
  exact ⟨E, PureShimuraBounds.M.impMulPos (PureShimuraBounds.M.maxGt_2 (PureShimuraBounds.M.maxGt_2 (PureShimuraBounds.M.maxGt_2 h (PureShimuraBounds.M.impPrimeGt (PureShimuraBounds.M.primeFactorsCardMem equivFinInProof R D.n three_pos))) (factorialBoundIdentity D C 3 T o m R z₀).2)
    (PureShimuraBounds.M.maxGt_2 (logLeNatAbs D C 3 T o m R z₀).2.1 (mk D C 3 T o m R z₀))) fun _ _ _ ⟨⟨⟨a, b⟩, c⟩, d, e⟩ =>
      ⟨is, P, a, c.1, b, e, fun N j A r s t => (c.2.2.2.2 N j A r s t).imp_right And.left, c.2.1, d⟩⟩
theorem equivFinRationalPointGt {ℱ : ℕ → ℕ} {S : EvenAevalIdentityValuationData} (equivFinInProof : PureShimuraBounds.submoduleCompletion ℱ) (fkImpl : PureShimuraBounds.M.ContainsSpecialLinearExistsSingle ℱ) (traceEqZero : PureShimuraBounds.M.SubringExistsSingleCondition ℱ S) {R} (z₀ : PureShimuraBounds.M.Z S R o C 3 m) (xs : PureShimuraBounds.M.elimInProof_4 m R x) (cm : D.FiniteDimensionalStarCondition (o.pr x))
    (cs : PureShimuraBounds.MvPolynomialMatrixCondition ℝ R (o.pr x)) : (PureShimuraBounds.M.Bp (ℱ (ℱ R)) fun _ v => ∀ σ, IsAlgebraicCoeffCondition v.V 1 σ → AIdentityRationalPointCondition C o m x σ) ∧ PureShimuraBounds.M.BsImpl (ℱ (ℱ R)) fun p v => ∀ σ, IsAlgebraicCoeffCondition v.V p σ → AIdentityRationalPointCondition C o m x σ := by
  have := equivFinInProof.subMemSubmodule z₀.sd.1
  have hGt_21 : m.RationalPointInProof (PureShimuraBounds.M.existsSingle_2 (ℱ R)) x := xs.cardFactorial
  have k : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ PureShimuraBounds.M.existsSingle_2 (ℱ R), σ a = a) → AIdentityRationalPointCondition C o m x σ := fun σ f => by
    have a := traceEqZero.at z₀.eq z₀.sd z₀.mvPolynomialInProof_3 cm cs σ f
    have b := adjoinIffMatrix z₀.up σ f
    refine ⟨a.1, a.2.1, b x hGt_21, fun x' i q z => b x' fun l => ?_⟩
    obtain ⟨t, rfl⟩ := (o.im.2 _ _).1 q.symm
    have w := fun l => (m.z1Impl l t x).trans (congrArg (· * _) (pow_one _))
    exact (w l).symm.subst (motive := (· ∈ PureShimuraBounds.M.existsSingle_2 (ℱ R))) (mul_mem (eq_inv_of_mul_eq_one_left ((w i).symm.trans z) ▸ inv_mem (hGt_21 i)) (hGt_21 l))
  exact ⟨PureShimuraBounds.M.impMulPos (fkImpl.rangeIdentity_2 (ℱ R)) fun _ _ _ f σ F => k σ (f σ (.inl F)),
    PureShimuraBounds.M.impValuationSubring (PureShimuraBounds.M.maxGt (PureShimuraBounds.M.primeImp (fkImpl.rangeIdentity_2 (ℱ R))) (PureShimuraBounds.M.onePosMatrixGt (ℱ R))) fun _ _ _ f σ F => k σ (f.1 σ (.inr ⟨f.2, F⟩))⟩
theorem elimEquivFin_9 {ℱ : ℕ → ℕ} {S : EvenAevalIdentityValuationData} (equivFinInProof : PureShimuraBounds.submoduleCompletion ℱ) (epImpl : GaloisActionOnPoints.IsAlgebraicSubringCondition_2) (e2 : GaloisActionOnPoints.OfRealCondition) (tendstoGtAtTop_2 : AdelicGaloisAction.ExpSymSubgroupCondition) (powDvdIdeal : MBImpl.ForAllDataIsLocalRingCondition) (inj : ValuationSubringAevalCondition) (matrixMemSubgroup : SubmoduleValuationCondition) (aevalEqSubring : ValuationSubringCondition_5) (canonicalHeights_5 : AddSubgroupMatrixCondition_4) (pderivGt : matrixInProof_72) (en : PureShimuraBounds.M.IsAlgebraicSubringCondition_2 ℱ)
    (al : PureShimuraBounds.M.PrimeValuationSubringCondition_2 ℱ S) (detMatrix : PureShimuraBounds.M.SubgroupMvPolynomialCondition ℱ S) (factorialBoundIdentity : PureShimuraBounds.M.ElimMvPolynomialCondition ℱ S) (fkImpl : PureShimuraBounds.M.ContainsSpecialLinearExistsSingle ℱ) (traceEqZero : PureShimuraBounds.M.SubringExistsSingleCondition ℱ S) (logLeNatAbs : PureShimuraBounds.M.SubmoduleCompletionCoprimeCondition ℱ S) (mk : PureShimuraBounds.M.ExpSymCoprimeCondition ℱ S) (rec : PureShimuraBounds.M.MeasurableSpaceMeasureCondition_2 ℱ S)
    (mvPolynomialIff : PureShimuraBounds.M.CoprimeSubalgebraConditionCondition_2 ℱ S) (valuationEqMinpoly : PureShimuraBounds.M.CoprimeSubalgebraConditionCondition ℱ S) : PureShimuraBounds.M.CoprimeLamCondition (PureShimuraBounds.casesZero ℱ) S := by
  intro D c 𝔱 R elimInProof_5
  have := equivFinInProof.subMemSubmodule elimInProof_5.1.1
  have factorialBound := elimInProof_5.2.1
  obtain ⟨T, o, m, z₀⟩ := detMatrix.mapDomainEqDegree rfl elimInProof_5.1 PureShimuraBounds.M.subringInProof_30
  have is := z₀.is
  obtain ⟨x, rfl, xs⟩ := (factorialBoundIdentity D _ 3 T o m _ z₀).1 c (pderivGt D c 𝔱 factorialBound).1 (PureShimuraBounds.M.subringMonoMatrix elimInProof_5.2.2.1)
  have r := xs.totalDegreeEqAeval
  obtain ⟨E, ev⟩ := subringGt_15 equivFinInProof epImpl e2 tendstoGtAtTop_2 en factorialBoundIdentity logLeNatAbs mk z₀
  have h := PureShimuraBounds.M.maxGt_2 (PureShimuraBounds.M.maxGt_2 ev (PureShimuraBounds.M.impPrimeGt xs.mvPolynomialEqAeval)) (equivFinRationalPointGt equivFinInProof fkImpl traceEqZero z₀.up xs (pderivGt D _ 𝔱 factorialBound).1 (PureShimuraBounds.M.subringMonoMatrix elimInProof_5.2.2.1)).1
  obtain ⟨⟨r1, r2⟩, -⟩ := rec D (S.C D) _ 𝔱 R rfl elimInProof_5
  refine ⟨PureShimuraBounds.M.impMulPos (PureShimuraBounds.M.maxGt_2 h r1) ?_, PureShimuraBounds.M.impValuationSubring (PureShimuraBounds.M.maxGt (PureShimuraBounds.M.maxGt r2 (valuationEqMinpoly D _ 𝔱 3 T o m _ elimInProof_5.up z₀))
    (PureShimuraBounds.M.primeImp (PureShimuraBounds.M.maxGt_2 h (PureShimuraBounds.M.maxGt_2 (mvPolynomialIff D _ 3 T o m _ z₀) (PureShimuraBounds.M.matrixEqMul_14 al rfl elimInProof_5.1))))) ?_⟩
  · rintro p v hp ⟨⟨⟨ev, pt⟩, fx⟩, rc⟩ M a
    obtain ⟨A, l, L, ixImpl, -⟩ := ev.logLeNatAbs M 0 (coprimeInProof hp a)
    exact formallyUnramifiedFiniteType inj matrixMemSubgroup aevalEqSubring canonicalHeights_5 ev r pt fx (rc _ (subringCard_2 ev.p3Impl a)) (coprimeInProof hp a) l L (powDvdIdeal T m v.V p ev.G A L (ixImpl rfl a))
  rintro p v hp ⟨⟨rc, etaleLam⟩, ⟨⟨ev, pt⟩, fx⟩, mvPolynomialIff, valuationLePow⟩ M j k
  obtain ⟨A, l, L, -, le⟩ := ev.logLeNatAbs M j k
  have bAImpl := ev.factorialBoundIdentity M j A k l (etaleLam M j A k l)
  refine ⟨bAImpl.1, formallyUnramifiedFiniteType inj matrixMemSubgroup aevalEqSubring canonicalHeights_5 ev r pt fx (rc _ j ((coprimeInProof hp ev.p3Impl).mul_left k)).1 k l L (etaleLam M j A k l),
    fun d k' α y y' hk sp => ?_⟩
  obtain ⟨η, rfl⟩ := (o.inj.2 α).2 ⟨d, hk⟩
  obtain ⟨z, rfl⟩ := o.im.1.ge sp.choose_spec.1.1
  obtain ⟨z', rfl⟩ := o.im.1.ge sp.choose_spec.2.1.1
  have k2Impl := k.mul_left (k'.pow_left 2)
  obtain ⟨A', l', -⟩ := ev.logLeNatAbs _ j k2Impl
  obtain ⟨t, t', cg⟩ := ((ev.factorialBoundIdentity _ j A' k2Impl l' (etaleLam _ j A' k2Impl l')).2 z z').1 (mul_assoc 3 M _ ▸ sp)
  have iso := (mvPolynomialIff valuationLePow d k' (.inr fun N => etaleLam N 0) η hk η (Subgroup.mem_zpowers η)).1
  rw [← o.eqv, ← o.eqv]
  refine (bAImpl.2 _ _).2 ⟨t, t', T.mvPolynomialNeAeval η t z ▸ T.mvPolynomialNeAeval η t' z' ▸ ⟨(iso.2 _).2 cg.1, (iso.2 _).2 cg.2.1, fun f h => ?_⟩⟩
  simpa only [smulInvSmulMulIdentityEq, inv_inv] using cg.2.2 (T.ρ η⁻¹ f) (m.valuationBound_12.2 ⟨fun a q => by
    rw [← mulIdentity_26, show a * η⁻¹ = η⁻¹ * (η * a * η⁻¹) by group, mulIdentity_26,
      (m.valuationBound_12.1 h).1 (η * a * η⁻¹) (le d η A' k' hk ((mul_assoc 3 M _).symm ▸ l') q)],
    (m.valuationBound_12.1 ((iso.1 _).1 ((fIdentity_3 η f).symm ▸ cardLePow_5 bot_le h))).2⟩)
theorem elimEquivFin_7 {ℱ : ℕ → ℕ} {S : EvenAevalIdentityValuationData} (equivFinInProof : PureShimuraBounds.submoduleCompletion ℱ) (epImpl : GaloisActionOnPoints.IsAlgebraicSubringCondition_2) (e2 : GaloisActionOnPoints.OfRealCondition) (tendstoGtAtTop_2 : AdelicGaloisAction.ExpSymSubgroupCondition) (aevalEqSubring : ValuationSubringCondition_5) (canonicalHeights_5 : AddSubgroupMatrixCondition_4) (pderivGt : matrixInProof_72) (en : PureShimuraBounds.M.IsAlgebraicSubringCondition_2 ℱ) (factorialBoundIdentity : PureShimuraBounds.M.ElimMvPolynomialCondition ℱ S) (fkImpl : PureShimuraBounds.M.ContainsSpecialLinearExistsSingle ℱ) (traceEqZero : PureShimuraBounds.M.SubringExistsSingleCondition ℱ S)
    (logLeNatAbs : PureShimuraBounds.M.SubmoduleCompletionCoprimeCondition ℱ S) (mk : PureShimuraBounds.M.ExpSymCoprimeCondition ℱ S) (rec : PureShimuraBounds.M.MeasurableSpaceMeasureCondition_2 ℱ S) (valuationEqMinpoly : PureShimuraBounds.M.CoprimeSubalgebraConditionCondition ℱ S) : PureShimuraBounds.M.MatSubmoduleCondition_2 (PureShimuraBounds.casesZero ℱ) S := by
  rintro D c 𝔱 _ T o m R elimInProof_5 z₀ rfl
  obtain ⟨M0, M3Impl, is, -⟩ := z₀.toLexIdentity
  have := equivFinInProof.subMemSubmodule elimInProof_5.1.1
  have factorialBound := elimInProof_5.2.1
  obtain ⟨x₀, rfl, xs⟩ := (factorialBoundIdentity D _ 3 T o m R z₀).1 c (pderivGt D c 𝔱 factorialBound).1 elimInProof_5.2.2.1
  have r := xs.totalDegreeEqAeval
  obtain ⟨E, ev⟩ := subringGt_15 equivFinInProof epImpl e2 tendstoGtAtTop_2 en factorialBoundIdentity logLeNatAbs mk z₀
  refine PureShimuraBounds.M.impValuationSubring (PureShimuraBounds.M.maxGt (PureShimuraBounds.M.maxGt (rec D (S.C D) _ 𝔱 R rfl elimInProof_5).1.2 (valuationEqMinpoly D _ 𝔱 3 T o m R elimInProof_5 z₀))
    (PureShimuraBounds.M.maxGt (PureShimuraBounds.M.primeImp ev) (equivFinRationalPointGt equivFinInProof fkImpl traceEqZero z₀.up xs (pderivGt D _ 𝔱 factorialBound).1 (PureShimuraBounds.M.subringMonoMatrix elimInProof_5.2.2.1)).2)) ?_
  rintro p v hp ⟨⟨rc, etaleLam⟩, ev, fx⟩ s δ Φ x I τ w y ty pxImpl z1Impl B W pt h
  have op := (T.up _ m.op.1).2.1 _ (mulAssocSubgroupMem m.op.1 δ)
  obtain ⟨g, a, k⟩ := subringMembership_57 aevalEqSubring ev.G W.1 op pt
  refine ⟨g, a, let ⟨η, b, on⟩ := k _ op; ⟨pt.smul a, fun f q l => by
    rw [← T.algebraicNumbersIdentity η, (m.valuationBound_12.1 q).1 η b, ← mul_smul]; exact on.2 f q l⟩, fun σ y' u F n M j c => ?_⟩
  obtain ⟨A, l, L, -⟩ := ev.logLeNatAbs M j c
  obtain ⟨η, b, on⟩ := k _ ((T.up _ L.1).2.1 _ (mulAssocSubgroupMem L.1 δ))
  have le : A ⊓ cjImpl δ A ≤ m.Γ ⊓ cjImpl δ m.Γ := inf_le_inf L.2.1 (Subgroup.comap_mono L.2.1)
  obtain ⟨p1, ε, e1, e2, e3Impl⟩ := h _ (mul_mem b.1 a) (sumBound_8 le on)
  obtain ⟨γ, d, d'⟩ := (subMembershipIff_3 is).1 (mul_mem b.1 a)
  obtain ⟨γ', f, f'⟩ := (subMembershipIff_3 is (g := δ * η * δ⁻¹)).1 b.2
  have F' : IsAlgebraicCoeffCondition v.V p σ := fun a h _ => F a h
  obtain ⟨β, q, sp, elimMono⟩ := aevalIdentity_150 (e := 1) canonicalHeights_5 ev (by simpa using B) W (by simpa using F') ((fx σ F').2.2.2 x _ pxImpl z1Impl) (pxImpl ▸ (fx σ F').2.1)
    (by simpa [pxImpl] using (rc _ j ((coprimeInProof hp ev.p3Impl).mul_left c)).2 _ ty) c l L (etaleLam M j A c l) le_rfl d (arithmeticActionIdentity_41 d' y) on p1
    ⟨ε, cardLePow_5 le e1, e2, fun i => cardLePow_5 le (e3Impl i)⟩ (fun f h => by simpa using F _ (vMembership_2 on.1.1 h)) n
  rw [show isAlgebraicIff β.1 * o.mat δ * isAlgebraicIff γ.1 = isAlgebraicIff (β * γ').1 * o.mat (δ * g) by
    rw [Units.val_mul, mulIdentity_7, ← d', ← f', mul_assoc, mul_assoc, ← map_mul, ← map_mul]; congr 2; group] at sp elimMono
  exact ⟨_, mul_mem q f, by rwa [← arithmeticActionMulIdentity, ← mulIdentity_6], (powIffEqv ev.P ev.i hp (Nat.mul_pos three_pos (nPos hp c)) (zModIdentity n)).1 elimMono⟩
end PureShimura.HeckeFrobenius.Q
namespace PureShimura.HeckeFrobenius.Q
open Matrix PureShimura.L PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof PureShimura.GradedRingModels.subgroupInProof.AlgebraicNumbersMatrixIntermediate PureShimura.IntegralExpansions
open PureShimura.HeckeFrobenius.P hiding mvPolynomialInProof_3
open PureShimura.AdelicGaloisAction.ShimuraDatumOperations (mulIdentity_7 injectiveInProof_5)
open PureShimura.AdelicGaloisAction (PrimrecConstCondition isAlgebraicIff mapMatrixIdentity_8 expSym_3 isSymmInProof expSym_2 expSym_5 expSym_4 linExpSym matrixEqZero_4 subMembershipLePow)
open PureShimura.matrixInProof_3 (valuationSubringInProof DenEqvCondition Eqv subalgebraMvPolynomial DimFinrankCondition ContainsSpecialLinearImpl idealEqFinrank algebraicIndependentEqZero mvPolynomialInProof_3 ActValidCondition MvPolynomialIsHomogeneousCondition_4 submoduleAddSubmonoid)
variable {D : Dt} {p d M N j e : ℕ} {v : valuationSubringInProof p} {V : ValuationSubring ℂ} {C : D.BaseBaseIsAlgebraicYData} {T : subgroupInProof} {o : SubgroupMatRangeMatData T D} {m : T.AlgebraicNumbersMatrixIntermediate} {g g' : T.G}
  {γ γ' : memPts D.n} {A : Subgroup T.G} {x x' : T.X} {σ : ℂ ≃+* ℂ} {u : ℕ → FlipCondition D.n ℤ} {E : FlipCondition D.n ℂ} {c y y' : MatrixMvPolynomialCondition D.n ℝ} {𝔱 : CoeffConstantZeroCondition D.n}
theorem elimM0 {ℱ : ℕ → ℕ} {S : EvenAevalIdentityValuationData} (equivFinInProof : PureShimuraBounds.submoduleCompletion ℱ) (epImpl : GaloisActionOnPoints.IsAlgebraicSubringCondition_2) (e2 : GaloisActionOnPoints.OfRealCondition) (tendstoGtAtTop_2 : AdelicGaloisAction.ExpSymSubgroupCondition) (inj : ValuationSubringAevalCondition) (matrixMemSubgroup : SubmoduleValuationCondition) (pderivGt : matrixInProof_72) (t1 : ContainsSpecialLinearComapIdentity) (en : PureShimuraBounds.M.IsAlgebraicSubringCondition_2 ℱ) (detMatrix : PureShimuraBounds.M.SubgroupMvPolynomialCondition ℱ S)
    (tor : PureShimuraBounds.M.TorsionPointsIsOfFinAddOrder ℱ) (factorialBoundRec : PureShimuraBounds.M.ValuationSubringPrimeCondition ℱ S) (factorialBoundIdentity : PureShimuraBounds.M.ElimMvPolynomialCondition ℱ S) (fkImpl : PureShimuraBounds.M.ContainsSpecialLinearExistsSingle ℱ) (traceEqZero : PureShimuraBounds.M.SubringExistsSingleCondition ℱ S) (rec : PureShimuraBounds.M.MeasurableSpaceMeasureCondition_2 ℱ S) (tyInProof : PureShimuraBounds.M.CoprimeSubalgebraConditionCondition_3 ℱ S) (denseInProof_3 : PureShimuraBounds.M.SubmoduleMeasureCondition ℱ S)
    (tyInProof_2 : PureShimuraBounds.M.CoprimeLamCondition ℱ S) (tyInProof_3 : PureShimuraBounds.M.MatSubmoduleCondition_2 ℱ S) : PureShimuraBounds.M.MatCondition_3 (PureShimuraBounds.casesZero ℱ) S := by
  intro D c 𝔱 R elimInProof_5 m₀ m0' matrixIdentity_5
  have := equivFinInProof.subMemSubmodule elimInProof_5.1.1
  have factorialBound := elimInProof_5.2.1
  obtain ⟨T, o, m, z₀⟩ := detMatrix.mapDomainEqDegree rfl elimInProof_5.1 PureShimuraBounds.M.subringInProof_30
  have is := z₀.is
  obtain ⟨b1Impl, b2Impl⟩ := factorialBoundIdentity D _ 3 T o m _ z₀
  obtain ⟨x, rfl, xs⟩ := b1Impl c (pderivGt D c 𝔱 factorialBound).1 (PureShimuraBounds.M.subringMonoMatrix elimInProof_5.2.2.1)
  have r := xs.totalDegreeEqAeval
  obtain ⟨E, P, idealSpan⟩ := elimGt_9 epImpl e2 tendstoGtAtTop_2 en elimInProof_5.1
  obtain ⟨f1, f2⟩ := equivFinRationalPointGt equivFinInProof fkImpl traceEqZero z₀.up xs (pderivGt D _ 𝔱 factorialBound).1 (PureShimuraBounds.M.subringMonoMatrix elimInProof_5.2.2.1)
  have rc := rec D (S.C D) _ 𝔱 R rfl elimInProof_5
  refine ⟨PureShimuraBounds.M.aevalEqAlgebraMap_14 (tyInProof_2 D _ 𝔱 R elimInProof_5).1, PureShimuraBounds.M.withReducibleLeRfl_3 (PureShimuraBounds.M.maxGt (denseInProof_3 D _ 𝔱 R elimInProof_5 m₀ m0' matrixIdentity_5) (tyInProof D _ 𝔱 3 T o m _ elimInProof_5.up z₀)) fun l _ lp _ ⟨d1, d2⟩ => ?_⟩
  have := equivFinInProof.subMemSubmodule (show 65536 ≤ l by omega)
  refine PureShimuraBounds.M.impValuationSubring (PureShimuraBounds.M.maxGt (PureShimuraBounds.M.maxGt (PureShimuraBounds.M.maxGt (PureShimuraBounds.M.maxGt d1 (tor D _ 𝔱 (3 * m₀) (ℱ R) elimInProof_5.up
      (by positivity) (equivFinInProof.mul _))) (PureShimuraBounds.M.maxGt (tyInProof_2 D _ 𝔱 R elimInProof_5).2 (tyInProof_3 D _ 𝔱 3 T o m _ elimInProof_5.up z₀ rfl)))
      (PureShimuraBounds.M.maxGt (PureShimuraBounds.M.maxGt rc.1.2 rc.2) (PureShimuraBounds.M.maxGt f2 (factorialBoundRec D _ 3 T o m (ℱ l) z₀.up _ 𝔱 l elimInProof_5.up rc.up lp (by omega) d2))))
      (PureShimuraBounds.M.primeImp (PureShimuraBounds.M.maxGt_2 (PureShimuraBounds.M.maxGt_2 (PureShimuraBounds.M.maxGt_2 b2Impl idealSpan) (PureShimuraBounds.M.coprimeGt three_pos)) (PureShimuraBounds.M.maxGt_2 f1 (PureShimuraBounds.M.impPrimeGt xs.mvPolynomialEqAeval))))) ?_
  rintro p v hp ⟨⟨⟨⟨totalDegreeIffEval, tr⟩, mapDomainEqDegree, fr⟩, ⟨rc, finsuppAntidiagIffDegree⟩, f2, toAffinePoint⟩, ⟨⟨⟨G, integrableGt, -, b3Impl, -⟩, i⟩, p3Impl⟩, f1, pt⟩
  obtain ⟨δ', ty⟩ := tr _ (t1 D _ 𝔱 factorialBound).1
  obtain ⟨δ, rfl⟩ := (o.inj.2 δ').2 ⟨_, ty.1.choose_spec⟩
  have ty' : PrimrecPrimrecRelCondition v (o.pr x) 𝔱 (o.mat δ) := matrixMapApply (Dvd.intro _ rfl) ty
  obtain ⟨I, τ₀, c₀⟩ := (inj T m v.V p G _).1 pt
  have z1Impl := (valuationIdentity_32 G c₀).2
  have z0 : T.ev x (m.z (I 0)) ≠ 0 := fun z => by simp [z] at z1Impl
  have q : ∀ l, T.ev ((Units.mk0 _ z0)⁻¹ • x) (m.z l) = (T.ev x (m.z (I 0)))⁻¹ * T.ev x (m.z l) := fun l => (m.z1Impl l _ x).trans (by simp)
  obtain ⟨τ, c⟩ := existsMvPowerSeriesMatrix c₀ (t := (Units.mk0 _ z0)⁻¹) (by simp [z1Impl])
  obtain ⟨s, Φ, B, h⟩ := toAffinePoint δ _ I τ ty' (secAdjoinIffEq _ x) (fun l => q l ▸ mul_mem (inv_mem (r _)) (r l)) c
  obtain ⟨w, W⟩ := matrixMemSubgroup T m v.V p G _ I τ c
  obtain ⟨j, f, specInProof, fd, pairIdentity, h⟩ := h w W
  obtain ⟨k, H, H1, H2⟩ := (b3Impl rfl).2 j f specInProof fd
  have singleMembership : ∀ {σ}, v.IsAlgebraicValuationCondition σ → IsAlgebraicCoeffCondition v.V 1 σ := fun F a h _ => by rw [pow_one]; exact F a h
  refine ⟨_, ⟨ty, fun h a b => tr h ⟨a, b⟩, fun σ F => (F.elim (fun F => f2 σ fun a h _ => F a h) fun F => f1 σ (singleMembership F)).imp_right And.left,
    totalDegreeIffEval.1, mapDomainEqDegree, ⟨fun σ y' u F n M j a => ?_, k, H, H1, secAdjoinIffEq _ x ▸ (H2 _ c.1).2 pairIdentity, fun y un => ?_⟩, fun σ u π F => finsuppAntidiagIffDegree σ u π (singleMembership F)⟩,
    totalDegreeIffEval.2, (b3Impl rfl).1⟩
  · obtain ⟨u₀, n₀⟩ := (f2 σ fun a h _ => F a h).2.1
    obtain ⟨β, b, rfl, e⟩ := existsSubMembershipY n₀ n
    have M0 := Nat.mul_pos three_pos (nPos hp a)
    obtain ⟨g, g1, g2⟩ := matIdentity_2 is b
    refine ⟨β, b, ?_, (powIffEqv P i hp M0 (zModIdentity n)).1 (eqvENoncommRing P i (eqvSubmodule_3 P i β.1 ((rc _ j (p3Impl.mul_left a)).2 _ ty' σ u₀ (fun a h _ => F a h) n₀))
      (mulIdentity_7 β.1 _ ▸ eqvExpSym P i (isSymmInProof (e _ (Nat.mul_pos M0 (pow_pos hp.pos j))))))⟩
    rw [← secAdjoinIffEq (Units.mk0 _ z0)⁻¹ x, ← o.eqv, ← secAdjoinIffEq s, B.pb.2, ← arithmeticActionIdentity_41 g2]
    exact impMulDivCancel ((integrableGt _).2 ⟨1, by rw [one_smul]; exact c.1.smul g1⟩)
  · obtain ⟨z, rfl⟩ := o.im.1.ge un.choose_spec.1.1
    obtain ⟨t, a⟩ := (integrableGt z).1 ⟨_, un.choose_spec.1⟩
    rw [← secAdjoinIffEq t z] at un ⊢
    obtain ⟨g, g1, -, g2⟩ := fr s δ Φ _ I τ w _ ty' (secAdjoinIffEq _ x) (by rw [q, inv_mul_cancel₀ z0]) B W a fun g b =>
      h _ (by rw [← m.fMembership_3 specInProof g b, T.algebraicNumbersIdentity]; exact (H2 _ a).1 un)
    obtain ⟨γ, b, b'⟩ := (subMembershipIff_3 is).1 g1
    exact ⟨γ, b, by rwa [map_mul, b'] at g2⟩
end PureShimura.HeckeFrobenius.Q
namespace PureShimura.HeckeFrobenius.subringInProof_17
open Matrix PureShimura.L PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof PureShimura.GradedRingModels.subgroupInProof.AlgebraicNumbersMatrixIntermediate PureShimura.IntegralExpansions PureShimura.HeckeFrobenius.Q MvPowerSeries
open PureShimura.HeckeFrobenius.P hiding mvPolynomialInProof_3
open PureShimura.AdelicGaloisAction (isAlgebraicIff expSym_3 isSymmInProof linExpSym)
open PureShimura.matrixInProof_3 (valuationSubringInProof DenEqvCondition Eqv idealEqFinrank algebraicIndependentEqZero)
variable {D : Dt} {p d : ℕ} {V : ValuationSubring ℂ} {C : D.BaseBaseIsAlgebraicYData} {T : subgroupInProof} {o : SubgroupMatRangeMatData T D} {m : T.AlgebraicNumbersMatrixIntermediate} {g : T.G} {s : ℂˣ} {x : T.X}
  {Φ : valuationSubringArithmeticAction T} {I : toLexInProof m} {τ : matrixInProof_7 T} {σ : ℂ ≃+* ℂ} {u : ℕ → FlipCondition D.n ℤ}
theorem sumIdentity_600 {ℱ : ℕ → ℕ} (equivFinInProof : PureShimuraBounds.submoduleCompletion ℱ) {n R} {ι : Type} [Fintype ι] (e : Module.Basis ι ℂ (MatrixMvPolynomialCondition n ℂ)) (a : ∀ i j, PureShimuraBounds.IsAlgebraicSubringCondition R (e i j))
    (l : n ≤ R) (B : PureShimuraBounds.ContainsSpecialLinearImpl R) : ∃ N : ι → Fin n → ℂ, (∀ i b, PureShimuraBounds.IsAlgebraicSubringCondition (ℱ R) (N i b)) ∧ ∀ (Δ : FlipCondition n ℂ) a b, Δ a b = ∑ i, (Δ *ᵥ e i) a * N i b := by
  obtain ⟨N, -, h⟩ := isAlgebraicEqSum e fun i j => PureShimuraBounds.M.rangeIffIsAlgebraic (a i j)
  let ε := e.indexEquiv (Pi.basisFun ℂ (Fin n))
  refine ⟨N, fun i b => ε.symm_apply_apply i ▸ equivFinInProof.instInvMatrix (E := of fun s t => e (ε.symm t) s) (E' := of fun t s => N (ε.symm t) s)
    (fun _ _ => a _ _) (mul_eq_one_comm.1 (Matrix.ext fun s t => ?_)) ((Fintype.card_fin n).trans_le l) B (ε i) b, h⟩
  rw [h 1 s t, Matrix.mul_apply, ← ε.symm.sum_comp]
  simp
theorem elimEquivFin_4 {ℱ : ℕ → ℕ} {S : EvenAevalIdentityValuationData} (equivFinInProof : PureShimuraBounds.submoduleCompletion ℱ) (m0 : AdelicGaloisAction.modelInProof_2) (fn : YUCondition) (t1 : CoreConditionSpanInsertCondition) (hk2Impl : MBImpl.SubgroupSubsemiringDepCondition) (matrixMembership : FinrankValuationConditionCondition) (inj : ValuationSubringAevalCondition) (tan : SubringMvPolynomialCondition_4) (injSubringIdentity : SubringIsDomainCondition)
    (injKey : ProConditionFamCondition) (aevalMemSubmodule : StarCastGtCondition) (mulEqDiagonal_2 : MatrixDimCondition) (isHomogeneousIffValuation : ValuationSubringPrimeCondition_3) (colIdentityIntegrableGt_2 : CardRangeCondition) (aevalDistinct_5 : ExpSymMatCondition) (pderivGt : matrixInProof_72) (submoduleInProof_36 : ContainsSpecialLinearComapIdentity) (detMatrix : PureShimuraBounds.M.SubgroupMvPolynomialCondition ℱ S) (cardEqNatDegree : PureShimuraBounds.M.PolynomialSubringCondition ℱ)
    (ofNatCond : PureShimuraBounds.M.logHeightDistinct ℱ S) (tor : PureShimuraBounds.M.TorsionPointsIsOfFinAddOrder ℱ) (fkImpl : PureShimuraBounds.M.ContainsSpecialLinearExistsSingle ℱ) (traceEqZero : PureShimuraBounds.M.SubringExistsSingleCondition ℱ S) (logLeNatAbs : PureShimuraBounds.M.SubmoduleCompletionCoprimeCondition ℱ S) (cardSubgroupZMod : PureShimuraBounds.M.OneSubgroupZModCondition ℱ) (rc : PureShimuraBounds.M.OneSubringCondition ℱ S) : PureShimuraBounds.M.OneSubringCondition_2 (PureShimuraBounds.casesZero ℱ) S := by
  intro D C 𝔱 R one e₀ elimInProof_5
  have := equivFinInProof.subMemSubmodule elimInProof_5.1.1
  obtain ⟨ρ, submoduleInProof_2⟩ := cardEqNatDegree D 𝔱 R one elimInProof_5
  obtain ⟨T, o, m, z₀⟩ := detMatrix.mapDomainEqDegree e₀ elimInProof_5.1 PureShimuraBounds.M.subringInProof_30
  have is := z₀.is
  obtain ⟨x, pxImpl, xs, h1, h2⟩ := existsElimMat equivFinInProof inj injKey aevalMemSubmodule submoduleInProof_36 ofNatCond tor logLeNatAbs submoduleInProof_2 z₀
  have r := xs.totalDegreeEqAeval
  have ae : ∀ i b, PureShimuraBounds.IsAlgebraicSubringCondition (ℱ R) (ρ.e i b) := fun i b => submoduleInProof_2.2.2.1 i (b, ())
  obtain ⟨N, matrixInProof_63, hN⟩ := sumIdentity_600 equivFinInProof ρ.e ae z₀.sd.2.1.1 z₀.sd.1
  refine PureShimuraBounds.M.impValuationSubring (PureShimuraBounds.M.maxGt (PureShimuraBounds.M.maxGt h2 (PureShimuraBounds.M.maxGt (rc D C 𝔱 R one e₀ elimInProof_5).2 (cardSubgroupZMod D 𝔱 R one elimInProof_5))) (PureShimuraBounds.M.primeImp (PureShimuraBounds.M.maxGt_2 (PureShimuraBounds.M.maxGt_2 h1 (PureShimuraBounds.M.maxGt_2 PureShimuraBounds.M.coprimeGtThreePosGt
    (equivFinRationalPointGt equivFinInProof fkImpl traceEqZero z₀.up xs (pxImpl ▸ (pderivGt D _ 𝔱 one.1).1) (pxImpl ▸ PureShimuraBounds.M.subringMonoMatrix elimInProof_5.2.2.1)).1)) (PureShimuraBounds.M.maxGt_2 (logLeNatAbs D C 3 T o m _ z₀).2.1
      (PureShimuraBounds.M.ofFiniteProdPosGt fun i => PureShimuraBounds.M.ofFiniteProdPosGt fun b => PureShimuraBounds.M.maxGt_2 (PureShimuraBounds.M.isFractionRingIsAlgebraicIffMem_2 (ae i b)) (PureShimuraBounds.M.isFractionRingIsAlgebraicIffMem_2 (matrixInProof_63 i b))))))) ?_
  rintro p v hp ⟨⟨⟨δ, ty, colIdentity, etaleLam⟩, rc, cardSubgroupZMod⟩, ⟨⟨G, cp, pt⟩, p3Impl, fx⟩, logLeNatAbs, idealInProof_6⟩ σ u π F n hπ a b
  obtain ⟨I, τ, c⟩ := (inj T m v.V p G x).1 pt
  have z0 := v.V.valuation.ne_zero_iff.1 ((valuationIdentity_32 G c).2 ▸ one_ne_zero)
  obtain ⟨τ, c⟩ := existsMvPowerSeriesMatrix c (t := (Units.mk0 _ z0)⁻¹) (by simp [(valuationIdentity_32 G c).2])
  obtain ⟨s, Φ, B⟩ := colIdentity _ I τ c fun i => (renameEqAeval _ x i).symm.subst (motive := (· ∈ AlgebraicNumbersImpl)) (mul_mem (inv_mem (r _)) (r i))
  have z : T.ev ((Units.mk0 _ z0)⁻¹ • x) (m.z (I 0)) = 1 := (renameEqAeval _ x _).trans (inv_mul_cancel₀ z0)
  have fx' := fun σ F => (fx σ F).2.2.2 _ _ (secAdjoinIffEq _ x) z
  have hUnitsIdentity_3 := (secAdjoinIffEq (Units.mk0 _ z0)⁻¹ x).trans pxImpl
  generalize (Units.mk0 _ z0)⁻¹ • x = y at *
  have u1 : ∀ σ u, IsAlgebraicCoeffCondition v.V 1 σ → C.SrcTgtCoreConditionToRData σ D.y₀ D.y₀ u → ∀ M : ℕ, M.Coprime p → expSym M (u M) 1 := fun σ u F n M k =>
    isSymmInProof (expSym_13 k (by simpa only [matrixEqOne_5, pow_zero, mul_one] using ((rc M 0 k).1 σ u F n).1))
  obtain ⟨w, tg, matrixInProof_26⟩ := tan D 𝔱 ρ C 3 T o m one three_pos dvd_rfl is y hUnitsIdentity_3
  obtain ⟨P, derivationSubmodule, eg⟩ := mulEqDiagonal_2 T m v.V p G y I τ w c z tg
  obtain ⟨s₁, l, e₁, -, f₁, d₁, cm⟩ := matrixInProof_26 δ ty.2.1
  obtain rfl : s = s₁ := mul_inv_eq_one.1 (unfoldEqInProof (m := m) (x := y) fun i => by rw [mul_smul, inv_smul_eq_iff.2 f₁.symm, B.pb.2])
  obtain ⟨i, hδ⟩ := ty.1
  obtain ⟨u', wf, -⟩ := (m0 D (linExpSym C) σ _ _ u n).1
  obtain ⟨d, θ, W, k, hθ, finiteTypeEqSpec, q⟩ := cardSubgroupZMod u u' (2 * i + 1) wf (subgroupZMod_64 t1 one.1 n)
  obtain ⟨θ, rfl⟩ := (o.inj.2 θ).2 ⟨d, hθ⟩
  obtain ⟨s', l', e₂, -, f₂, d₂, -⟩ := matrixInProof_26 θ finiteTypeEqSpec
  have al := (constantCoeffEqAlgebraicNumbers G c B.isMaximalIffAlgebraMap.2 z f₂).2
  obtain ⟨Θ, pb⟩ := (matrixMembership T).2.2 s' θ al
  obtain ⟨A₁, -, L₁, -, j₁⟩ := logLeNatAbs 1 0 (Nat.coprime_one_left p)
  obtain ⟨A, iA, L, -⟩ := logLeNatAbs _ 0 (k.pow_left 2)
  have E := etaleLam _ 0 A (k.pow_left 2) iA L
  have le := fun η h => (j₁ d η A k h iA).trans (Subgroup.comap_mono L₁.2.1)
  have iso := hk2Impl T m m v.V p θ A A o.can.1 G G L.2.1 L.2.1 E E (le θ hθ) (fun a r => by simpa using le θ⁻¹ (matInProof_2 hθ) r)
    fun x => iff_of_true (existsValuationSubringAlgebraMap cp _) (existsValuationSubringAlgebraMap cp _)
  have integrableGt := (injSubringIdentity T m v.V p G A L.1 L.2.1 E).1 y I τ c
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have minpolyIdentity := colIdentityIntegrableGt_2 T m v.V p G s δ Φ y I τ A π s' θ Θ σ B (aevalEquivEqMinpoly fn isHomogeneousIffValuation aevalDistinct_5 is G B z fun σ F => ⟨fx' σ F,
      (fx σ F).2.1.imp fun u n => by rw [pxImpl] at n; exact ⟨hUnitsIdentity_3.symm ▸ n, u1 σ u F n⟩⟩) z (by
      have := congrArg det (eg s δ Φ _ B.pb.1 B.pb.2 (d₁ Φ B.pb.1))
      rw [det_mul, det_mul, mul_comm, mul_right_inj' derivationSubmodule, det_diagonal] at this
      rw [det_smul, this, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib, map_prod]
      refine Finset.prod_eq_one fun j _ => ?_
      rw [map_mul, ty.2.2.2 _ 1 _ (ρ.e.ne_zero _) (by simpa using isWeightedHomogeneousIffFilter ρ (ρ.J _, 0)) (e₁ _), zpow_one, ← map_mul, inv_mul_cancel₀ p0, map_one])
    L.1 (le_inf L.2.1 (le θ hθ)) integrableGt hπ pb f₂ (fun j => integrableGt _ (by
      obtain ⟨j', t⟩ := valuationEqOne_23 ((iso.2 y).2 c.1)
      have := (v.V.valuation_le_one_iff _).2 (c.1.1 j')
      rw [← f₂, renameEqAeval, map_mul, t, mul_one, v.V.valuation_le_one_iff] at this
      refine m.valuationBound_12.2 ⟨wMemSubmodule (le θ hθ) (subEqZeroMatrixMembershipEq pb (m.fMembership_2 j)), (m.valuationBound_12 (A := ⊥)).1 ?_ |>.2⟩
      rw [algebraMapIdentity_180 pb al]
      exact mul_mem (m.topBound bot_le (m.supportedMembership this)) ((iso.1 _).1 (by rw [fIdentity_3]; exact m.topBound bot_le (m.lamMembership _ j)))))
    F (fx' σ F).1 fun a r => evalIffAeval fn m0 is hp v p3Impl (fx' σ F) (hUnitsIdentity_3.symm ▸ n) (u1 σ u F n) hδ hθ k (cm θ finiteTypeEqSpec) f₂ q ⟨L.2.1 r, le θ hθ r⟩
  have smImpl : ∀ {X : FlipCondition D.n ℂ}, TrdegOverCondition v 1 X → ∀ a b, v.V.valuation (X a b) < 1 := by
    rintro _ ⟨X, t, rfl⟩ a b
    exact (map_mul _ _ _).trans_lt (mul_lt_one_of_lt_of_le (by rw [pow_one]; exact v.lt) ((v.V.valuation_le_one_iff _).2 (subringIff_9.1 t a b)))
  rw [hN (_ - _) a b, ← inv_div (σ π)]
  refine v.V.valuation.map_sum_lt one_ne_zero fun j _ => (map_mul _ _ _).trans_lt (mul_lt_one_of_lt_of_le
    (fin ρ (g := idealEqFinrank (o.mat θ)) (g' := idealEqFinrank (o.mat θ⁻¹)) (fun i a => (idealInProof_6 i a).1) (smImpl ?_) (mapMatrixInProof (Rat.castHom ℂ) hθ.2.1.1) (by rw [← castEqMatrix, matEqOne, singleIdentity_4])
      (fun _ => xIdentity_73 finiteTypeEqSpec (ρ.tor _)) e₂ (fun j => valuationLtOne_52 derivationSubmodule (eg s' θ Θ _ pb f₂ (d₂ Θ pb)) minpolyIdentity (j.cast o.can.2.symm)) ?_ (fun x t k a => ?_) j a)
    ((v.V.valuation_le_one_iff _).2 (idealInProof_6 j b).2))
  · have t : o.mat θ - isAlgebraicIff (u (p ^ (2 * i + 1))) = (p : ℚ) • (((p ^ (2 * i) : ℕ) : ℚ) / d) • isAlgebraicIff W := by
      rw [(eq_inv_smul_iff₀ (Nat.cast_ne_zero.2 hθ.1.ne')).2 q, smul_smul, smul_smul]; congr 1; push_cast; ring
    refine ((subringMembershipSubIdentity (show expSym (p ^ 1) (u p) (u (p ^ (2 * i + 1))) by
      rw [pow_one]; exact zModIdentity n p _ (pow_pos hp.pos _) (dvd_pow_self p (2 * i).succ_ne_zero))).add
      (TrdegOverCondition.existsCharZeroIsAlgClosed ⟨_, psImpl (adjoinEqZero hp k _) (primrecGtEncode W), ((congrArg idealEqFinrank t).trans (matrixSubIdentityEq _ _)).trans (by rw [pow_one]; rfl)⟩)).subringLinearMap ?_
    rw [subIdentity_18]; abel
  · refine (pow_eq_one_iff_of_nonneg zero_le (Nat.sub_ne_zero_of_lt hp.one_lt)).1 ?_
    rw [← map_pow, div_pow, ← map_pow, hπ, map_neg, map_natCast, div_self (neg_ne_zero.2 p0), map_one]
  · obtain ⟨w, r, e⟩ := ((rc 1 1 (Nat.coprime_one_left p)).1 σ u F n).2 x t k a
    rw [subIdentity_18, singleIdentity_4, one_mul, pow_one, pow_one] at e
    exact (congrArg _ e).trans_lt ((map_mul _ _ _).trans_lt (mul_lt_one_of_lt_of_le v.lt ((v.V.valuation_le_one_iff _).2 r)))
end PureShimura.HeckeFrobenius.subringInProof_17
