import P.IntegralShimuraModels.IntegralAffineCharts.Push

set_option autoImplicit false
noncomputable section
namespace PureShimura.IntegralAffineCharts.addSubgroupToAffine
open Matrix MvPolynomial NumberField PureShimura.matrixInProof_3 DetIdentityAlgAlgebraicNumbersToData IsLocalRing
open Subring (inclusion)
open IntegralLieConnections (subsemiringDep addSubgroupLam)
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {s : DepTauCardDepData} {K : dualNumber} {W : DetIdentityAlgAlgebraicNumbersToData D C s K} {l N : ℕ} {H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData s.N l} {p : ℕ} [hp : Fact p.Prime] {v : valuationSubringInProof p}
  {M M' d : ℕ} {R R' : Type} [CommRing R] [CommRing R'] {δ : W.CardSubMembershipCondition v M R} {δ' : W.CardSubMembershipCondition v M' R'} {a : EtaleCoordinates v C s M} {b : EtaleCoordinates v C s M'}
  {ι : R →+* a.R} {ι' : R' →+* b.R} {y : MatrixMvPolynomialCondition D.n ℝ} {α : FlipCondition D.n ℚ} {j : Fin W.n} {i : Fin (C.r 3)} {E : Matrix (Fin s.N) (Fin D.n) ℂ}

theorem dvdRflMk (mvPolynomialEval_4 : IsNoetherianRingFiniteTypeCondition) (tendstoGtCompletion : AddSubmonoidProjCondition) (residueEqZero_2 : EtaleValuationSubringCondition) (evalEqFderiv : SubringCharZeroCondition) (algebraizeAlgebraMap : RangeEtaleCondition) : xMemCard := by
  intro D C s K W l H N A p hp v P r m c 𝔱 den M cp a ⟨R, _, δ, ι, h⟩ U hU x y hy E n b g t u
  haveI := isAlgClosedResidueField v.V
  choose g₀ e₀ using fun l => h.cp.2.2.1 (g l)
  have submoduleInProof_2 : ∀ z : a.R →+* v.V, IsUnit (∑ l, b l * z (g l)) ↔ ∑ l, residue _ (b l) * residue _ (z (ι (g₀ l))) ≠ 0 := fun z => by
    simp only [← residue_ne_zero_iff_isUnit, map_sum, map_mul, fun l => residueIdentity_3 (uniformBounds z (e₀ l))]
  have t := relativeInequalityAt h t
  have etaleLam := lamEtale A mvPolynomialEval_4 δ
  obtain ⟨Q, _, η, η', cm, -, e, -, un, -⟩ := algebraizeAlgebraMap δ.S (MvPolynomial (Fin n) δ.S) R MvPolynomial.C δ.lam
  have algebraMapEqSingle : ∀ (ζ : Q →+* ResidueField v.V) (z : a.R →+* v.V) (ε : δ.S →+* v.V), ζ.comp η = (residue _).comp (eval₂Hom ε b) →
      ζ.comp η' = (residue _).comp (z.comp ι) → (ζ (∑ l, η (X l) * η' (g₀ l)) ≠ 0 ↔ IsUnit (∑ l, b l * z (g l))) := fun ζ z ε e e' => by
    have e : ∀ q, ζ (η q) = _ := RingHom.congr_fun e
    have e' : ∀ q, ζ (η' q) = _ := RingHom.congr_fun e'
    simp only [submoduleInProof_2, map_sum, map_mul, e, e', RingHom.comp_apply, eval₂Hom_X']
  obtain ⟨ζ, z1Impl, z2Impl⟩ := un _ ((residue _).comp (eval₂Hom ((x.comp ι).comp δ.lam) b)) ((residue _).comp (x.comp ι))
    (RingHom.ext fun q => congrArg (residue v.V) (eval₂Hom_C _ _ q))
  obtain ⟨β, b1Impl, b2Impl⟩ := (evalEqFderiv _ Unit (fun _ => Q) (fun _ => η) fun _ => e etaleLam).1 () _ (RingHom.ker ζ) (RingHom.ker_isPrime ζ)
    ((algebraMapEqSingle ζ x _ z1Impl z2Impl).2 u)
  obtain ⟨lv, le, k, realInProof_67, mvPolynomialInProof, condInrFilterGt, op⟩ := δ.mulMemToSubmodule.idealMembership_2
  have powEqMul_2 : k ∈ W.B v.V.toSubring (3 * M) (W.i δ.j) :=
    (op 1 (one_mem _)).elim fun n u => ⟨realInProof_67, IsIntegral.of_pow n.succ_pos (mul_one (k ^ (n + 1)) ▸ u)⟩
  obtain ⟨G, NumberFieldSubringCondition_4, hSumIdentityIdentity⟩ := P.evalGt_4 _ _ lv k powEqMul_2
  have ch : ∀ {y} {ε : δ.S →+* v.V}, W.Pt y (comapIffValuation_3 v ε) → HasDerivAtCondition v C (W.i δ.j) y := fun t => A.subMemSubmodule (ε := RingHom.comp _ (inclusion δ.mulMemToSubmodule.le)) (t.finrankBound δ.mulMemToSubmodule.le)
  have key : ∃ (n : ℕ) (f : _), Bd v C (3 * M) (W.i δ.j) f ∧ ∀ y (ε : δ.S →+* v.V), W.Pt y (comapIffValuation_3 v ε) → f y = G y ^ n * eval₂Hom ε b β := by
    clear b1Impl b2Impl
    induction β using MvPolynomial.induction_on with
    | C q =>
      obtain ⟨n, u⟩ := op q q.2
      obtain ⟨f, B, e⟩ := P.evalGt_4 _ _ lv _ ⟨mul_mem (pow_mem realInProof_67 _) (le q.2), u⟩
      exact ⟨n + 1, f, B, fun y ε t => by
        rw [eval₂Hom_C]; exact (e y t.zModIff (ch t).2.1).toPIdentity (((hSumIdentityIdentity y t.zModIff (ch t).2.1).pow _).mul (t q))⟩
    | add q q' i i' =>
      obtain ⟨n, f, B, e⟩ := i
      obtain ⟨n', f', B', e'⟩ := i'
      exact ⟨n + n', _, (addMemMulMem (addMemMulMem B (valuationBound_31 NumberFieldSubringCondition_4 n')).2 (addMemMulMem B' (valuationBound_31 NumberFieldSubringCondition_4 n)).2).1, fun y ε t => by
        simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, e y ε t, e' y ε t, map_add]; push_cast; ring⟩
    | mul_X q l i =>
      obtain ⟨n, f, B, e⟩ := i
      exact ⟨n, _, (addMemMulMem B (cGt_6 (b l))).2, fun y ε t => by
        simp only [Pi.mul_apply, e y ε t, map_mul, eval₂Hom_X']; push_cast; ring⟩
  obtain ⟨n', f, FInProof, SubringUnivCondition⟩ := key
  have y1Impl : ∃ y ∈ D.submoduleSubmodule U c, HasDerivAtCondition v C (W.i δ.j) y ∧ v.V.valuation ((f * G) y) = 1 := by
    have c := ch (ε := (x.comp ι).comp δ.lam) t
    obtain ⟨z, hVMembership, ez⟩ := (subringIff_4 c.1).1 (mulEqOne_34 (toSubringLeSubring A c powEqMul_2.2) (sBoundIsIntegralLe (sup_le (sLeSubring_2 (ε := (x.comp ι).comp δ.lam) t) (subringBound_13 A c.1)) condInrFilterGt))
    have g1 := valuationEqOne_9 (NumberFieldSubringCondition_4.1 y c) hVMembership (by rw [((hSumIdentityIdentity y c.1 c.2.1).mul ez).toPIdentity (mul_inv_cancel₀ mvPolynomialInProof ▸ vMemLinearMap c.1), map_one])
    refine ⟨y, hy, c, ?_⟩
    rw [Pi.mul_apply, SubringUnivCondition y ((x.comp ι).comp δ.lam) t, map_mul, map_mul, map_pow, g1, residueIffSubmonoidEnd.1 fun w => b1Impl ((RingHom.congr_fun z1Impl β).trans w)]
    simp
  have SubringEqvCondition := (addMemMulMem FInProof NumberFieldSubringCondition_4).2
  obtain ⟨j, α, a1, a2, a3, a4Impl, c', w⟩ := den M cp U hU _ _ _ SubringEqvCondition SubringEqvCondition (fun _ => rfl) y1Impl y1Impl
  have w := valuationEqOne_9 (SubringEqvCondition.1 _ c') (SubringEqvCondition.1 _ c') w
  have g1 := valuationEqOne_9 (NumberFieldSubringCondition_4.1 _ c') (FInProof.1 _ c') (mul_comm (f _) _ ▸ w)
  obtain ⟨ε, t'⟩ := existsOneMemInclusion (S := δ.S) v fun q u => (op q u).elim fun _ u => (subringIff_4 c'.1).1 (aMemT_2 mvPolynomialInProof ((subringIff_4 c'.1).2
    ⟨_, (v.V.valuation_le_one_iff _).1 (by rw [map_inv₀, g1, inv_one]), A.fderivIdentity (hSumIdentityIdentity _ c'.1 c'.2.1) fun e => by simp [e] at g1⟩) (toSubringLeSubring A c' u))
  obtain ⟨ζ', powMemAddSubmonoid, finCasesExacts⟩ := b2Impl _ ((residue _).comp (eval₂Hom ε b)) (residueIffSubmonoidEnd.2 (by
    simpa only [Pi.mul_apply, SubringUnivCondition _ ε t', map_mul, map_pow, g1, one_pow, one_mul, mul_one] using w))
  obtain ⟨x₁, ⟨rfl, connInProof⟩, -⟩ := (residueEqZero_2 _ _ _ etaleLam).1 v.V ε (ζ'.comp η') (by
    rw [RingHom.comp_assoc, ← cm, ← RingHom.comp_assoc, powMemAddSubmonoid]; exact RingHom.ext fun q => congrArg (residue v.V) (eval₂Hom_C _ _ q))
  obtain ⟨x', rfl, E', o⟩ := on tendstoGtCompletion P h (x₀ := x₁) t'
  exact ⟨α, x', E', ⟨⟨j, a1⟩, a2, a3, a4Impl⟩, o, (algebraMapEqSingle ζ' x' _ powMemAddSubmonoid connInProof.symm).1 finCasesExacts⟩

end PureShimura.IntegralAffineCharts.addSubgroupToAffine
