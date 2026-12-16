import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.DetLeSubgroup
import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.ExistsLeNatAbs
import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.SubalgebraSubmoduleMatrix
import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.TwoToSubring

set_option autoImplicit false
noncomputable section
namespace PureShimura.ChevalleyGroups
open Matrix PureShimura.L
open PureShimuraBounds.subalgebraInProof_2 (argInProof_2 subgroupInProof Sc subgroupBound existsSubgroupNatAbs existsSubgroupIsUnit existsSubgroupIsUnit_2 existsSubgroupIsUnit_3 existsIsUnitFactorial_6 submoduleMemPow)
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
theorem _root_.PureShimuraBounds.subalgebraInProof_2.aevalIdentity : argInProof_2 (subgroupInProof · 3) MatrixAnalyticOnNhdCondition rfl := fun n l H σ R₀ hR sz => ⟨_, PureShimuraBounds.subalgebraInProof_2.valuationBound_19 σ sz (PureShimuraBounds.subalgebraInProof_2.rBound_8 hR), Nat.succ_pos _, fun Λ R _ A ok ν s nd hs g hg => by
  have γ := σ.valuationLtOne le_rfl ok.mvPolynomialIdentity
  have γ' := σ.valuationLtOne le_rfl ok.unit'
  have hS : ∀ v ∈ (Λ : Set (Fin l → ℤ)), ∀ w ∈ (Λ : Set (Fin l → ℤ)), v + w ∈ (Λ : Set (Fin l → ℤ)) := fun _ a _ b => add_mem a b
  obtain ⟨g, h0, rfl⟩ := (subringIdentity_8 A γ.two _).ge hg
  obtain ⟨a, ⟨a1, rfl⟩, -⟩ := γ.centerInvariant hS nd hs ((γ.aevalIdentityInl_6 hS).ge h0)
  have e : A.subtype.mapMatrix (F H s a) = F H s fun i => (a i : R) := by
    rw [F, map_list_prod, List.map_map]; exact congrArg (fun f => (s.map f).prod) (funext fun i => mapMatrixIdentity_3 _ γ.two i _)
  have a2 : ∀ i, i ∉ s → (a i : R) = 0 := fun i b => congrArg Subtype.val (a1 i b)
  exact ⟨_, ⟨fun i => (a i).2, a2, e⟩, fun b hb => (γ'.centerInvariant hS nd hs (γ'.submonoidEqOne hS (fun i => (hs i).1) _).1).unique
    ⟨hb.2.1, e.symm.trans hb.2.2⟩ ⟨a2, rfl⟩⟩⟩
theorem _root_.PureShimuraBounds.subalgebraInProof_2.rel : argInProof_2 (subgroupInProof · 3) MvPolynomialCardCondition rfl := fun n l H σ R₀ hR sz => by
  have hT := subgroupBound hR sz
  obtain ⟨c, _, c0, c1, c2⟩ := existsSubgroupNatAbs σ sz hT.1
  refine ⟨c, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ R _ A ok => ?_⟩
  have γ := c2 c le_rfl _ ok.mvPolynomialIdentity
  have γ' := c2 c le_rfl _ ok.unit'
  refine ⟨valuationIdentityIdentity_5 γ'.two, fun g h => ⟨γ'.lieInProof_4 h, aMembership_3 γ.two h, (γ'.mulEqOne h).imp fun _ a => ⟨a.1, a.2.1⟩⟩, fun i hi =>
    ⟨γ'.addIdentity_59 hi, (σ.topInProof i).imp fun _ a => a.1, fun ν u a => mulEqPow_4 ν u i a, fun j hj => ⟨fun e a ha b hb => ?_, fun e => ?_⟩⟩⟩
  · obtain ⟨y, h1, h2⟩ := γ.specIdentity_2 hi hj e ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨_, (subringIdentity_8 A γ.two _).le ⟨y, h1, rfl⟩, ?_⟩
    have := congrArg A.subtype.mapMatrix h2
    simp only [map_mul, mapMatrixIdentity_3 _ γ.two] at this
    exact this
  · obtain ⟨m, ν, d⟩ := σ.arithmeticActionIdentity_3 hi e
    exact ⟨m, ν, Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial (Int.natAbs_pos.2 d.ne) (c1 d))), d.two,
      d.ackMembership γ'.toTwoFamGenSymData (γ'.arithmeticActionIdentity_3 d)⟩
theorem _root_.PureShimuraBounds.subalgebraInProof_2.aevalEqPolynomial_2 : argInProof_2 (subgroupInProof · 4) MonotoneCharZeroCondition rfl := fun n l H σ R₀ hR sz => by
  have hT := subgroupBound hR sz
  obtain ⟨c, _, c0, -, c2⟩ := existsSubgroupNatAbs σ sz hT.1
  obtain ⟨V, v0, hV⟩ := σ.detNeSingle
  have c3Impl := Nat.le_mul_of_pos_right c (Int.natAbs_pos.2 v0)
  refine ⟨_, PureShimuraBounds.subalgebraInProof_2.detLeSubgroup σ sz hT.1 ‹_› hV, c0.trans_le c3Impl, fun _ R _ A ok => ?_⟩
  have γ := c2 _ c3Impl _ ok.mvPolynomialIdentity
  have γ' := c2 _ c3Impl _ ok.unit'
  refine ⟨fun g hg => submonoidOneIdentity (p := fun g => ∃ t ∈ T H A, ∃ e ∈ U H A Set.univ, g = t * e) ⟨1, one_mem _, 1, one_mem _, by simp⟩
    ?_ ?_ ((valuationIdentityIdentity_5 γ'.two).le hg), fun t ht => ?_⟩
  · rintro t ht _ - ⟨t', a, e, b, rfl⟩
    exact ⟨_, mul_mem ht a, e, b, (mul_assoc _ _ _).symm⟩
  · rintro i hi - a ha _ - ⟨t, b, e, d, rfl⟩
    obtain ⟨t', t1, t2, t3Impl⟩ := mulEqOne_12 b
    refine ⟨t, b, _, mul_mem (submonoidSubsetClosureMem_2 (Ψ := Set.univ) hi trivial (mul_mem (aMembership_3 γ.two (gMembership (Λ := ⊤) t1) i i) ha)) d, ?_⟩
    rw [← one_mul (x H i a), ← t2, mul_assoc t, mulIdentity_532 t1, mul_assoc, mul_assoc, ← mul_assoc t', t3Impl, one_mul]
  obtain ⟨t, h, rfl⟩ := (subringIdentity_15 A).ge ht
  refine (subringIdentity_8 A γ.two _).le ⟨_, ?_, map_pow _ t _⟩
  clear ht
  induction h using Submonoid.closure_induction with
  | one => rw [one_pow]; exact one_mem _
  | mul a b ha hb h1 h2 =>
    obtain ⟨a, rfl⟩ := tEqDiagonal ha
    obtain ⟨b, rfl⟩ := tEqDiagonal hb
    rw [(commute_diagonal a b).mul_pow]; exact mul_mem h1 h2
  | mem t h =>
    obtain ⟨ν, u, -, -, rfl⟩ := h
    obtain ⟨e, he⟩ : V.det ∣ (V.det.natAbs : ℤ) := Int.dvd_natAbs.2 dvd_rfl
    rw [univIdentitySupIdentityEq, pow_mul, ← zpow_natCast, he, mul_comm, _root_.zpow_mul, ← smulIdentity, ← vecMul_one ν, ← vecMul_smul, ← adjugate_mul,
      ← vecMul_vecMul, vecMul_eq_sum]
    generalize (u ^ c) ^ e = z
    refine Finset.sum_induction _ (fun ν => H.finrankEqSubmodule ν z ∈ U H ⊤ Set.univ) (fun a b c d => by rw [← singleEqMul]; exact mul_mem c d)
      (by simp [SingleSubmoduleSpanCoprimeData.finrankEqSubmodule]) fun k _ => ?_
    obtain ⟨i, j, m, -, d⟩ := hV k
    rw [smulIdentity]; exact γ.topMembership_4 (Ψ := Set.univ) d trivial trivial _
end PureShimura.ChevalleyGroups
namespace PureShimura.ChevalleyGroups
open Matrix PureShimura.L
open PureShimuraBounds.subalgebraInProof_2 (argInProof_2 subgroupInProof Sc subgroupBound existsSubgroupNatAbs existsSubgroupIsUnit existsSubgroupIsUnit_2 existsSubgroupIsUnit_3 existsIsUnitFactorial_6 submoduleMemPow)
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
open Decompositions (ProjectiveVarietiesCondition diagonalFMembershipDiagonal StdIsUnitSepKaData subringPadicAlgCl)
theorem _root_.PureShimuraBounds.subalgebraInProof_2.factorialBound : argInProof_2 (subgroupInProof · 3) NumberFieldFinrankCondition_2 rfl := fun n l H σ R₀ hR sz => by
  have hT := subgroupBound hR sz
  obtain ⟨c, _, c0, c1⟩ := existsSubgroupIsUnit σ sz hT.1
  refine ⟨c, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ R _ ok ν g h => ?_⟩
  obtain ⟨γ, δ⟩ := c1 c le_rfl _ ok.unit'
  exact ⟨⟨γ.factorialBound h.2 h.1.exists_right_inv.choose_spec (fun _ _ a => (a trivial).elim) fun _ _ a => (a trivial).elim,
    fun ⟨u, a, u', b, m, c, d, e⟩ => d ▸ γ.isUnitLead a b c.1 e⟩, fun _ => γ.xMemIntegralBound δ⟩
theorem _root_.PureShimuraBounds.subalgebraInProof_2.subgroupEquiv_2 : argInProof_2 (subgroupInProof · 7) SubfieldCountableCondition rfl := fun n l H σ R₀ hR sz => by
  have hT := subgroupBound hR sz
  obtain ⟨c1, _, c0, h1⟩ := existsSubgroupIsUnit σ sz hT.1
  obtain ⟨c2, _, h2⟩ := existsSubgroupIsUnit_3 σ sz hT.1
  have := σ.ofInjOnRange.to_subtype
  choose D D' hD using fun w : {w | SubmoduleCenCondition H w} => existsIsUnitFactorial_6 σ sz hT.1 w.2
  obtain ⟨c, e0, e1, e2, e3Impl⟩ : ∃ c, c ≤ subgroupInProof R₀ 7 ∧ c1 ≤ c ∧ c2 ≤ c ∧ subgroupInProof R₀ 6 ≤ c :=
    ⟨subgroupInProof R₀ 6, by omega, by omega, by omega, le_rfl⟩
  refine ⟨c, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun _ => ⟨((Set.toFinite {w : {w | SubmoduleCenCondition H w} | ∃ (k : Type) (_ : Field k), IsUnit (c.factorial : k) ∧
    ∃ g g' : FlipCondition n k, SubMatrixRelEqCases H w.1 g g'}).image fun w => D w c e3Impl).toFinset, ?_, fun R _ _ ok g => ?_⟩⟩
  · simp only [Set.Finite.mem_toFinset]
    rintro _ ⟨w, a, rfl⟩ i j f
    have z : (c.factorial : ℚ) ≠ 0 := by exact_mod_cast c.factorial_ne_zero
    rw [← w.2.2.2 (H.wt j), not_not.1 (mt ((hD w c e3Impl a ℚ _ (mul_inv_cancel₀ z)).mon i j) (by simpa [aevalEqPolynomial_2, z] using f))]
  simp only [Set.Finite.mem_toFinset]
  obtain ⟨γ, δ⟩ := h1 c e1 R ok.unit'
  obtain ⟨r, hr⟩ := ok.unit'.exists_right_inv
  have q : ∀ (d : FlipCondition n ℤ) k, (c.factorial : R) • g = d.map (Int.cast : ℤ → R) * k ↔ g = aevalEqPolynomial_2 r d * k := fun d k => by
    rw [aevalEqPolynomial_2, smul_mul_assoc]
    exact ⟨fun e => by rw [← e, smul_smul, mul_comm, hr, one_smul], fun e => by rw [e, smul_smul, hr, one_smul]⟩
  simp only [q, valuationIdentityIdentity_5 γ.two]
  refine ⟨fun h => ?_, ?_⟩
  swap
  · rintro ⟨_, ⟨⟨w, a, rfl⟩, k, b, rfl⟩, -⟩
    have s := hD w c e3Impl a R r hr
    exact ⟨(IsUnit.of_mul_eq_one _ s.inv).mul (γ.lieInProof_4 b).1, s.hm.mul (γ.lieInProof_4 b).2⟩
  let φ := IsLocalRing.residue R
  have u : IsUnit (c.factorial : IsLocalRing.ResidueField R) := map_natCast φ _ ▸ ok.unit'.map φ
  obtain ⟨g', e⟩ := h.1.exists_right_inv
  obtain ⟨w, w1Impl, s, s', s1, s2⟩ := (γ.map φ).subalgebraEndStep (δ.map φ) (h2 c e2 _ u) (mapMatrixInProof_6 φ h.2) (by rw [← map_mul, e, map_one])
  have t := hD ⟨w, w1Impl⟩ c e3Impl ⟨_, _, u, _, _, s1⟩ R r hr
  have k1Impl := γ.lift (Λ := ⊤) δ φ IsLocalRing.residue_surjective ((t.hm.fderivIdentity t.inv).mul h.2) (Decompositions.mulEqOne_6 (mul_eq_one_comm.1 t.inv) e)
    (fun _ _ a => (a trivial).elim) (fun _ _ a => (a trivial).elim) (by rwa [map_mul, ← (SubMatrixRelEqCases.toPIdentity (δ.map φ) w1Impl.1 s1 (t.map φ)).2])
  refine ⟨_, ⟨⟨⟨w, w1Impl⟩, ⟨_, _, u, _, _, s1⟩, rfl⟩, _, k1Impl, by rw [← mul_assoc, t.inv, one_mul]⟩, ?_⟩
  rintro _ ⟨⟨⟨v, v1⟩, a, rfl⟩, k, b, rfl⟩
  obtain ⟨k', b1Impl, b2Impl, -⟩ := γ.mulEqOne b
  have k2Impl := mul_mem k1Impl b1Impl
  rw [mul_assoc, mul_assoc, b2Impl, mul_one] at k2Impl
  have k3 := (γ.map φ).submoduleMatrixInvInvMem (δ.map φ) (mapMatrixMemTop φ γ.two k2Impl) (mapMatrixInProof_4 φ ((t.mon.fderivIdentity t.inv).mul (hD _ c e3Impl a R r hr).mon))
  obtain rfl : v = w := AddEquiv.ext fun y => w.symm_apply_eq.1 (LinearMap.congr_fun (σ.oneIdentity_72 (Decompositions.baseElim σ) k3 fun z p =>
    ⟨(σ.rangeMembership k3).1 z p.1, trivial, p.2.2.trans_eq ((v1.2.2 z).symm.trans ((congrArg (· ⬝ᵥ 1) (w.apply_symm_apply _)).symm.trans (w1Impl.2.2 _)))⟩) y)
  rfl
end PureShimura.ChevalleyGroups
namespace PureShimura.ChevalleyGroups.Decompositions
open Matrix PureShimura.L
open PureShimuraBounds.subalgebraInProof_2 (argInProof_2 subgroupInProof Sc subgroupBound existsSubgroupNatAbs existsSubgroupIsUnit existsSubgroupIsUnit_2 existsSubgroupIsUnit_3 existsIsUnitFactorial_6 submoduleMemPow)
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
theorem _root_.PureShimuraBounds.subalgebraInProof_2.rangeFilterEqMul : argInProof_2 (subgroupInProof · 4) ForAllDataSubringCondition rfl := fun n l H σ R₀ hR sz => by
  have hT := subgroupBound hR sz
  classical
  obtain ⟨c, _, hc⟩ := existsSubgroupIsUnit_2 σ sz hT.1
  refine ⟨c + n ^ n + 1, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ k _ ok => ?_⟩
  have γ := hc _ (by omega) k ok.unit'
  refine ⟨fun g hg => ?_, fun w a w' b u p u' q e => ?_, ?_⟩
  · obtain ⟨u, a, s, b, r⟩ := γ.rangeFilterEqMul (baseElim σ) (baseElim σ) hg
    exact ⟨u, a, s, rangeFilter.N γ.toTwoFamGenSymData b, r⟩
  · obtain ⟨a1, _, a2, -⟩ := γ.gMemRangeFilter a
    obtain ⟨b1Impl, _, b2Impl, -⟩ := γ.gMemRangeFilter b
    exact γ.statement_eq_proof_type (logBoundDiagonal γ.toTwoFamGenSymData a1) (by simpa only [map_zero] using a2.aevalIff_3 0) b1Impl b2Impl p q e
  · obtain ⟨r, r1, r2⟩ := γ.submoduleZModEqAlg (Λ := Λ) (hc _ (by omega) _ ok.mvPolynomialIdentity).two
    refine ⟨Finset.univ.image r, Finset.card_image_le.trans (by simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]; omega),
      fun g hg => ?_, fun g hg => ?_⟩
    · obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 hg
      exact rangeFilter.N γ.toTwoFamGenSymData (r1 f)
    · obtain ⟨f, t⟩ := r2 g (γ.gMemRangeFilter hg)
      exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ f), t⟩
theorem _root_.PureShimuraBounds.subalgebraInProof_2.matrixEqSubmodule : argInProof_2 (subgroupInProof · 4) ForAllDataValuationSubringCondition_2 rfl := fun n l H σ R₀ hR sz => by
  have hT := subgroupBound hR sz
  obtain ⟨c, _, hc⟩ := existsSubgroupIsUnit_2 σ sz hT.1
  refine ⟨c + 1, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ K _ O ok g hg => ?_⟩
  have γ' := hc _ (by omega) _ ok.mvPolynomialIdentity
  exact ⟨γ'.int hg, γ'.matrixEqSubmodule (baseElim σ) hg⟩
theorem _root_.PureShimuraBounds.subalgebraInProof_2.toLinearMapToAddMonoidHom : argInProof_2 (subgroupInProof · 4) IsAlgClosedLamCondition rfl := fun n l H σ R₀ hR sz => by
  have hT := subgroupBound hR sz
  obtain ⟨c, _, hc⟩ := existsSubgroupIsUnit_2 σ sz hT.1
  obtain ⟨c1, _, h1⟩ : ∃ c1 ≤ n, ∀ a, (H.wt a ⬝ᵥ 1).natAbs ≤ c1 := ⟨n, le_rfl, fun a => (PureShimuraBounds.subalgebraInProof_2.heightLogHeight σ a).1.le⟩
  refine ⟨c + c1 + 1, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ K _ O ok d hd η hη h g hg k hk f => ?_⟩
  have γ' := hc _ (by omega) _ ok.mvPolynomialIdentity
  have γ := (γ'.map O.toSubring.subtype).toTwoFamGenSymData
  by_cases d0 : d = 0
  · exact ⟨1, one_mem _, fun i j => by simp [d0]⟩
  obtain ⟨δ, rfl⟩ := isUnit_iff_ne_zero.2 d0
  obtain ⟨u, a1, t, a2, k1Impl, a3, rfl⟩ := γ'.matrixEqSubmodule (baseElim σ) hg
  obtain ⟨t', b1Impl, b2Impl⟩ := mulEqOne_12 a2
  obtain ⟨u1, b3Impl, b4Impl⟩ := mulIdentity_81 b1Impl a1
  obtain ⟨v, pointSubmoduleLePow, phiInProof⟩ := invInv γ b3Impl
  obtain ⟨k', phiInProof_2, aclInProof⟩ := mulEqOne γ a3
  obtain ⟨primrecGtUnpair, c2, c3Impl⟩ := mulIdentity_81 hη b3Impl
  have e1 : t' * (u * t * k1Impl) = u1 * k1Impl := by rw [← mul_assoc, ← mul_assoc, b4Impl, mul_assoc u1, mul_eq_one_comm.1 b2Impl, mul_one]
  have e2 : v * primrecGtUnpair * η = k1Impl * k * k' := by
    rw [mul_assoc, ← c3Impl, ← mul_one u1, ← aclInProof, ← mul_assoc u1, ← e1, ← mul_assoc η, ← mul_assoc η, mulIdentity_144 hη b1Impl, mul_assoc t', f,
      ← mul_assoc t', e1, ← mul_assoc, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 phiInProof, one_mul]
  obtain ⟨z, z1Impl, z2Impl⟩ := invInv γ (γ'.uMemMvPolynomial (mul_mem pointSubmoduleLePow c2) hη (e2 ▸ aMembership_3 γ'.two (mul_mem (mul_mem a3 hk) phiInProof_2))).1
  obtain ⟨e, -, rfl⟩ := coeffIff.1 hη
  have p1 := γ'.mulMemMvPolynomial hd h pointSubmoduleLePow z1Impl (by
    rw [← mul_one (z * v * _), ← phiInProof, ← mul_assoc, mul_assoc _ _ u1, c3Impl, ← mul_assoc, mul_assoc z, mul_eq_one_comm.1 z2Impl, one_mul])
  obtain ⟨v', p2, p3Impl⟩ := invInv γ p1
  have pi := powIdentity_13 (H := H) 1 δ
  have e3Impl : H.finrankEqSubmodule 1 δ * t' * (u * t * k1Impl) = v' * H.finrankEqSubmodule 1 δ * k1Impl := by
    rw [mul_assoc, e1, ← mul_assoc, ← one_mul (H.finrankEqSubmodule 1 δ * u1), ← mul_eq_one_comm.1 p3Impl, mul_assoc v', mul_assoc _ (H.finrankEqSubmodule (-1) δ),
      ← mul_assoc (H.finrankEqSubmodule (-1) δ), mul_eq_one_comm.1 pi, one_mul, mul_assoc _ v, mul_eq_one_comm.1 phiInProof, mul_one]
  have q : ∀ {A B : FlipCondition n K} (ν), (∀ a, (H.wt a ⬝ᵥ ν).natAbs ≤ c1) → A ∈ G H Λ O.toSubring → B ∈ G H Λ O.toSubring → ∀ i j,
      δ.1 ^ (c + c1 + 1) * (A * H.finrankEqSubmodule ν δ * B) i j ∈ O := fun ν r a b i j => by
    have := normLeCard (normLeCard (aMembership_3 γ'.two a) (g' := δ.1 ^ (c + c1 + 1) • H.finrankEqSubmodule ν δ) fun s t => by
      rw [Matrix.smul_apply, SingleSubmoduleSpanCoprimeData.finrankEqSubmodule, diagonal_apply, smul_eq_mul]
      split_ifs
      · rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← _root_.zpow_natCast, ← _root_.zpow_add]
        exact powMemA hd (by have := r s; omega)
      · rw [mul_zero]; exact zero_mem _) (aMembership_3 γ'.two b) i j
    rwa [mul_smul_comm, smul_mul_assoc] at this
  refine ⟨_, mul_mem (subringMembership_5 1 δ) b1Impl, fun i j => ?_⟩
  rw [e3Impl, inv_eq_right_inv (mulEqOne_6 (mulEqOne_6 (mul_eq_one_comm.1 p3Impl) pi) aclInProof), ← mul_assoc k']
  exact ⟨q 1 h1 (gMembership_2 p2) a3 i j, q (-1) (fun a => by rw [dotProduct_neg, Int.natAbs_neg]; exact h1 a) phiInProof_2 (gMembership_2 p1) i j⟩
end PureShimura.ChevalleyGroups.Decompositions
namespace PureShimura.ChevalleyGroups.Decompositions
open Matrix PureShimura.L
open PureShimuraBounds.subalgebraInProof_2 (argInProof_2 subgroupInProof Sc subgroupBound existsSubgroupNatAbs existsSubgroupIsUnit existsSubgroupIsUnit_2 existsSubgroupIsUnit_3 existsIsUnitFactorial_6 submoduleMemPow)
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
open IsLocalRing
theorem _root_.PureShimuraBounds.subalgebraInProof_2.existsSubgroupIsLocalRing {n l : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} (σ : Std H) {R₀ : ℕ} (hR : PureShimuraBounds.ContainsSpecialLinearImpl R₀) (sz : Sc R₀ H.L) : ∃ c₀ ≤ 2 * subgroupInProof R₀ 3, ∀ c : ℕ, c₀ ≤ c → ∀ (R : Type) [CommRing R] [IsLocalRing R],
    IsUnit (c.factorial : R) → StdIsUnitSepKaData H R ∧ ∀ Λ, SubringIsUnitCondition H R Λ := by
  obtain ⟨c1, _, h1⟩ := existsSubgroupIsUnit_2 σ sz (PureShimuraBounds.subalgebraInProof_2.rBound_8 hR)
  obtain ⟨c2, _ : c2 ≤ subgroupInProof R₀ 3, -, h2⟩ := PureShimuraBounds.subalgebraInProof_2.factorialBound n l H σ R₀ hR sz
  refine ⟨c1 + c2, by omega, fun c hc R _ _ u => ?_⟩
  have γ := h1 c (by omega) R u
  refine ⟨γ, fun Λ ν g hg => (h2 Λ R (subringInProof_78 (isUnitFactorial (by omega) u)) ν g ⟨?_, logBoundDiagonal γ.toTwoFamGenSymData hg⟩).2 inferInstance hg⟩
  obtain ⟨g', -, e⟩ := mulEqOne γ.toTwoFamGenSymData hg
  exact ⟨⟨g, g', e, mul_eq_one_comm.1 e⟩, rfl⟩
open PureShimuraBounds.subalgebraInProof_2 (existsSubgroupIsLocalRing)
theorem _root_.PureShimuraBounds.subalgebraInProof_2.aevalIff_3 : argInProof_2 (subgroupInProof · 4) LieSubmonoidCondition rfl := fun n l H σ R₀ hR sz => by
  have hT := subgroupBound hR sz
  obtain ⟨c, _, hc⟩ := existsSubgroupIsLocalRing σ hR sz
  refine ⟨c + 1, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ K _ O ϖ d ok g hg => ?_⟩
  haveI : IsLocalRing O.toSubring := inferInstanceAs (IsLocalRing O)
  obtain ⟨γ', b⟩ := hc _ (by omega) _ ok.mvPolynomialIdentity
  have γ := (γ'.map O.toSubring.subtype).toTwoFamGenSymData
  obtain ⟨ν, p, k, q, r⟩ := γ'.toSubringMembership_3 (isUnitMemMaximalIdeal d) hg
  obtain ⟨k', q', e⟩ := mulEqOne γ q
  refine ⟨ν, ⟨p, k', q', ?_⟩, fun μ ⟨p', k1Impl, q1Impl, r1⟩ => γ'.toSubringSubtypeEq (isUnitMemMaximalIdeal d) (b Λ) p p' (mul_mem q q1Impl) (r.trans (mul_assoc k k1Impl _ ▸ unpairPair.mul r1 k))⟩
  have := (r.symm γ).mul k'
  rwa [← mul_assoc, mul_eq_one_comm.1 e, one_mul] at this
theorem _root_.PureShimuraBounds.subalgebraInProof_2.countableSubmodule : argInProof_2 (subgroupInProof · 4) ForAllDataValuationSubringCondition_3 rfl := fun n l H σ R₀ hR sz => by
  have hT := subgroupBound hR sz
  classical
  obtain ⟨c, _, hc⟩ := existsSubgroupIsLocalRing σ hR sz
  refine ⟨c + n ^ n * n + 1, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ K _ O ϖ q d ok q0 hq ν t ht => ?_⟩
  haveI : IsLocalRing O.toSubring := inferInstanceAs (IsLocalRing O)
  obtain ⟨γ', b⟩ := hc _ (by omega) _ ok.mvPolynomialIdentity
  have γ := (γ'.map O.toSubring.subtype).toTwoFamGenSymData
  obtain ⟨ρ, τ⟩ := freeAlgebraLePow O.toSubring
  obtain ⟨s, nd, -, hs⟩ := mvPolynomialEqRange (H := H) (mvPolynomialInProof_3 Λ ν 0)
  obtain ⟨r, r1, r2⟩ := γ'.submoduleZModEqAlg (Λ := Λ) (A := ⊤) (γ'.map (Subring.topEquiv (R := O.toSubring)).symm.toRingHom).two
  obtain ⟨e, e1, e2, starIdentity_2⟩ : ∃ e : Fin n → ℕ, (∀ i ∈ s, (e i : ℤ) = H.wt i ⬝ᵥ ν) ∧ (∀ i, i ∉ s → e i = 0) ∧
      ∑ i ∈ t, (H.wt i ⬝ᵥ ν).toNat = ∑ i, e i := by
    refine ⟨fun i => if i ∈ t then (H.wt i ⬝ᵥ ν).toNat else 0, fun i p => ?_, fun i p => ?_, by rw [Finset.sum_ite_mem, Finset.univ_inter]⟩
    · obtain ⟨p, p'⟩ := (hs i).1 p
      simp only [if_pos ((ht i).2 p)]; omega
    · have : H.wt i ∈ Λ → ¬(0 : ℤ) < H.wt i ⬝ᵥ ν := fun a b => p ((hs i).2 ⟨a, b⟩)
      by_cases f : i ∈ t
      · have := this ((ht i).1 f)
        simp only [if_pos f]; omega
      · simp only [if_neg f]
  rw [starIdentity_2]
  have comapIffValuation : ∀ {k : ℕ} {z : ℤ}, (k : ℤ) = z → (ϖ ^ z).1 = ϖ.1 ^ k := fun h => by rw [← h, _root_.zpow_natCast, Units.val_pow_eq_pow_val]
  let submoduleInProof_39 : (Fin n → ℕ) → Type := fun e => ∀ i, subsemiringMvPolynomial O ϖ ρ (e i)
  have cBImpl : ∀ e, Nat.card (submoduleInProof_39 e) = q ^ ∑ i, e i := fun e => by
    rw [Nat.card_pi, ← Finset.prod_pow_eq_pow_sum]; exact Finset.prod_congr rfl fun i _ => by rw [cardIdentity_108 d τ, hq]
  haveI specInProof_3 : ∀ e, Finite (submoduleInProof_39 e) := fun e => Nat.finite_of_card_ne_zero (by rw [cBImpl]; positivity)
  let cs : FlipCondition n K → Set (FlipCondition n K) := fun g => (g * ·) '' G H Λ O.toSubring
  let matrixInProof_953 : submoduleInProof_39 e → Set (FlipCondition n K) := fun ξ => cs (H.finrankEqSubmodule ν ϖ * F H s fun i => (ξ i).1)
  let ψ : submoduleInProof_39 e ⊕ (Σ p : (Fin n → Fin n) × {i // i ∈ s}, submoduleInProof_39 (e - Pi.single p.2.1 1)) → Set (FlipCondition n K) := Sum.elim matrixInProof_953 fun p =>
    cs (O.toSubring.subtype.mapMatrix (r p.1.1) * (H.finrankEqSubmodule ν ϖ * F H s fun i => (p.2 i).1))
  generalize hS : {S : Set (FlipCondition n K) | ∃ k ∈ G H Λ O.toSubring, S = (k * H.finrankEqSubmodule ν ϖ * ·) '' G H Λ O.toSubring} = 𝒮
  have sub : 𝒮 ⊆ ψ '' Set.univ := by
    rw [← hS]
    rintro _ ⟨k, hk, rfl⟩
    obtain ⟨M, p, rfl⟩ := gEqSubtype γ'.two hk
    obtain ⟨μ, u, hu, y, hy, f⟩ := γ'.oneLeValuation r1 r2 ν p
    obtain ⟨a, a1, a2, a3, a4Impl, ackBound_2⟩ := γ'.cNePolynomial (isUnitMemMaximalIdeal d).mem (isUnitMemMaximalIdeal d).isUnitIffEval (isUnitMemMaximalIdeal d).evalLePow (b Λ) τ nd hs hu hy
    have ackBound_3 : ∀ i, ϖ.1 ^ e i * a i ∈ O.toSubring := fun i => by
      by_cases z : i ∈ s
      · rw [← comapIffValuation (e1 i z)]; exact a3 i
      · rw [a1 i z, mul_zero]; exact zero_mem _
    rcases f with rfl | ⟨f, i, i1Impl, i2Impl, rfl⟩
    · exact ⟨.inl fun i => ⟨a i, a2 i, ackBound_3 i⟩, trivial, ((submoduleEqIntegralBound γ).2 ackBound_2).symm⟩
    refine ⟨.inr ⟨(f, ⟨i, (hs i).2 i1Impl⟩), fun j => ⟨a j, a2 j, ?_⟩⟩, trivial, ((submoduleEqIntegralBound γ).2 ?_).symm⟩
    · show ϖ.1 ^ (e j - (Pi.single i 1 : Fin n → ℕ) j) * a j ∈ _
      by_cases z : j = i
      · rw [z, Pi.single_eq_same, ← comapIffValuation (z := -1 + H.wt i ⬝ᵥ ν) (by have := e1 i ((hs i).2 i1Impl); have := i1Impl.2; omega)]
        exact a4Impl i i2Impl
      · rw [Pi.single_eq_of_ne z]; exact ackBound_3 j
    · rw [map_mul, mul_assoc]; exact ackBound_2.mul _
  have fin := (Set.finite_univ.image ψ).subset sub
  have z0 : ∀ (ξ : submoduleInProof_39 e) i, i ∉ s → (ξ i).1 = 0 := fun ξ i p => valueEqZero_701 τ (e2 i p) _
  refine ⟨𝒮.ncard, fin.cast_ncard_eq.symm, ?_, ?_⟩
  · rw [← cBImpl, ← Set.ncard_univ]
    refine Set.ncard_le_ncard_of_injOn matrixInProof_953 (fun ξ _ => hS ▸ ⟨_, lamMemPow (s := s) (a := fun i => (ϖ ^ (H.wt i ⬝ᵥ ν)).1 * (ξ i).1) fun i p =>
      leSupRightMvPolynomialMem (vNeZero ((hs i).1 p)) ((hs i).1 p).1 (by rw [comapIffValuation (e1 i p)]; exact (ξ i).2.2), congrArg cs (mulEqPow_21 _ _ _ _)⟩) (fun ξ _ finiteIndexInProof _ f => ?_) fin
    have := ((submoduleEqIntegralBound γ).1 f).mul (H.finrankEqSubmodule (-ν) ϖ)
    rw [← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 (powIdentity_13 ν ϖ), one_mul, one_mul] at this
    exact funext fun i => Subtype.ext (congrFun (bEqA_2 γ nd hs τ γ'.toTwoFamGenSymData (z0 finiteIndexInProof) (z0 ξ) (fun i => (finiteIndexInProof i).2.1) (fun i => (ξ i).2.1) this) i)
  · have h1 := (Set.ncard_le_ncard sub (Set.finite_univ.image ψ)).trans (Set.ncard_image_le Set.finite_univ)
    rw [Set.ncard_univ, Nat.card_sum, Nat.card_sigma, cBImpl] at h1
    have h2 : ∀ p : (Fin n → Fin n) × {i // i ∈ s}, q * Nat.card (submoduleInProof_39 (e - Pi.single p.2.1 1)) = q ^ ∑ i, e i := fun p => by
      rw [cBImpl, ← pow_succ']
      congr 1
      rw [show 1 = ∑ j, (Pi.single p.2.1 1 : Fin n → ℕ) j by simp, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have := e1 _ p.2.2
      have := ((hs _).1 p.2.2).2
      by_cases z : j = p.2.1
      · simp [z]; omega
      · simp [z]
    have h3 : Fintype.card ((Fin n → Fin n) × {i // i ∈ s}) ≤ n ^ n * n := by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
      exact Nat.mul_le_mul_left _ ((Fintype.card_subtype_le _).trans_eq (Fintype.card_fin n))
    refine (Nat.mul_le_mul_left q h1).trans ?_
    rw [mul_add, Finset.mul_sum, Finset.sum_congr rfl fun p _ => h2 p, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
theorem _root_.PureShimuraBounds.subalgebraInProof_2.logLeFinrank : argInProof_2 (subgroupInProof · 5) BinaryPolynomialTopCondition rfl := fun n l H σ R₀ hR sz => by
  have hT := subgroupBound hR sz
  obtain ⟨c, _ : c ≤ subgroupInProof R₀ 4, -, h⟩ := PureShimuraBounds.subalgebraInProof_2.countableSubmodule n l H σ R₀ hR sz
  refine ⟨c + 1, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ K _ O ϖ q d ⟨b, b1Impl, b2Impl⟩ q0 hq ν t ht => ?_⟩
  obtain ⟨m, p1, p2, p3Impl⟩ := h Λ K O ϖ q d ⟨b * (c + 1 : ℕ), mul_mem b1Impl (natCast_mem _ _), by
    rw [← b2Impl, Nat.factorial_succ, Nat.cast_mul, mul_assoc]⟩ q0 hq ν t ht
  refine ⟨m, p1, p2, Nat.le_of_mul_le_mul_left (p3Impl.trans ?_) q0⟩
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (by nlinarith)
end PureShimura.ChevalleyGroups.Decompositions
namespace PureShimura.ChevalleyGroups.Decompositions
open Matrix PureShimura.L
open PureShimuraBounds.subalgebraInProof_2 (argInProof_2 subgroupInProof Sc subgroupBound existsSubgroupNatAbs existsSubgroupIsUnit existsSubgroupIsUnit_2 existsSubgroupIsUnit_3 existsIsUnitFactorial_6 submoduleMemPow)
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
open PureShimuraBounds.subalgebraInProof_2 (existsSubgroupIsLocalRing)
theorem _root_.PureShimuraBounds.subalgebraInProof_2.subgroupInProof_55 : argInProof_2 (subgroupInProof · 4) ForAllDataValuationSubringCondition_4 rfl := fun n l H σ R₀ hR sz => by
  have hT := subgroupBound hR sz
  obtain ⟨c, _, hc⟩ := existsSubgroupIsLocalRing σ hR sz
  obtain ⟨N, _, hN⟩ : ∃ N, N = 3 * (n + 1) ^ n ∧ ∀ Λ (A : Type) [CommRing A] (B : Subring A), StdIsUnitSepKaData H B → ∀ g ∈ rangeFilter H Λ B,
    submoduleInProof_6 H B (LatticeSubmoduleCondition H B {i | H.wt i ∈ Λ}) N g := ⟨_, rfl, submoduleMemPow σ⟩
  refine ⟨c + N + 5 * n + 1, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ K _ O ϖ hϖ ok ν k hk h => ?_⟩
  haveI : IsLocalRing O.toSubring := inferInstanceAs (IsLocalRing O)
  obtain ⟨γ', b⟩ := hc _ (by omega) _ ok.mvPolynomialIdentity
  have γ := (γ'.map O.toSubring.subtype).toTwoFamGenSymData
  have W : ∀ {Λ g}, g ∈ G H Λ O.toSubring → submoduleInProof_6 H O.toSubring (LatticeSubmoduleCondition H O.toSubring {i | H.wt i ∈ Λ}) (n + N + (n + 0 + n)) g := fun {Λ g} hg => by
    obtain ⟨u, a1, s, a2, v, a3, t, a4Impl, v', ackBound_2, rfl⟩ := γ'.rangeFilterEqMul_2 (b Λ) (baseElim σ) (baseElim σ) hg
    have p : ∀ {ν g}, g ∈ mvPolynomialInProof_6 H Λ O.toSubring ν → submoduleInProof_6 H O.toSubring (LatticeSubmoduleCondition H O.toSubring {i | H.wt i ∈ Λ}) n g := fun h =>
      .mvPolynomialInProof_6 γ'.toTwoFamGenSymData h fun i p a q => ⟨vNeZero p, p.1, q⟩
    exact ((p a1).mul matrixEqZero_15 (hN Λ K _ γ' s a2)).mul matrixEqZero_15 (((p a3).mul matrixEqZero_15 (.tor a4Impl)).mul matrixEqZero_15 (p ackBound_2))
  let Q : Fin n → K → Prop := fun i a => H.wt i ≠ 0 ∧ H.wt i ∈ Λ ∧ a ∈ O.toSubring ∧ (ϖ ^ (-(H.wt i ⬝ᵥ ν))).1 * a ∈ O.toSubring
  show submoduleInProof_6 H O.toSubring Q _ k
  by_cases z : ϖ⁻¹.1 ∈ O.toSubring
  · exact (W hk).mono (by omega) fun i a q => ⟨q.1, q.2.1, q.2.2,
      mul_mem (zpow_mem (show ϖ ∈ O.toSubring.toSubmonoid.units from ⟨hϖ, z⟩) _).1 q.2.2⟩
  have idealSpan_2 : ∀ i a, ∀ r ∈ O.toSubring, Q i a → Q i (r * a) := fun i a r p q =>
    ⟨q.1, q.2.1, mul_mem p q.2.2.1, by rw [mul_left_comm]; exact mul_mem p q.2.2.2⟩
  obtain ⟨u, a1, m, a2, u', a3, rfl⟩ := γ'.evalIffAeval (ν := -ν) (b Λ) hk fun s t f r r1 r2 => by
    have := mul_mem (aMembership_3 γ'.two h s t) r1
    rw [SingleSubmoduleSpanCoprimeData.finrankEqSubmodule, SingleSubmoduleSpanCoprimeData.finrankEqSubmodule, mul_diagonal, diagonal_mul, mul_right_comm, mul_assoc _ _ r, r2, mul_one, ← Units.val_mul, ← _root_.zpow_add,
      iffSubmoduleIffIntermediateField hϖ z] at this
    rw [sub_dotProduct, dotProduct_neg (H.wt t)] at f
    omega
  have pi := powIdentity_13 (H := H) ν ϖ
  have zzImpl : ∀ v ∈ evalGt Λ (-ν), v ⬝ᵥ ν = 0 := fun v p => neg_eq_zero.1 ((dotProduct_neg _ _).symm.trans (subalgebraIff.1 p).2)
  have lo : ∀ {i}, H.wt i ∈ mvPolynomialInProof_3 Λ (-ν) 0 → H.wt i ⬝ᵥ ν ≤ 0 := fun p => by have := p.2; rw [dotProduct_neg] at this; omega
  have h1 : unpairPair H Λ O.toSubring (m * (u' * H.finrankEqSubmodule ν ϖ)) (H.finrankEqSubmodule ν ϖ) :=
    ((submoduleZMod_26 hϖ a3 fun i _ p => ⟨p.1, lo p⟩).mul m).trans ⟨m, biSupMonoComapLe inf_le_left a2, mulIdentity_231 a2 zzImpl ϖ⟩
  obtain ⟨k3, k4, k5⟩ := ((h1.symm γ).mul (H.finrankEqSubmodule (-ν) ϖ * u)).trans (c := 1) ⟨_, h, by simp only [mul_assoc, one_mul]⟩
  obtain ⟨s, nd, e, hs⟩ := mvPolynomialEqRange (H := H) (mvPolynomialInProof_3 Λ (- -ν) 0)
  obtain ⟨a, p1, p2, rfl⟩ := existsTwoCenterInvariant γ'.toTwoFamGenSymData nd hs a1
  rw [mulEqPow_21, mul_assoc, mul_eq_one_comm.1 pi, mul_one, one_mul] at k5
  have p3Impl := aMembership_20 γ γ'.toTwoFamGenSymData nd hs (fun i q => by rw [p2 i q, mul_zero]) (k5 ▸ aMembership_3 γ'.two k4)
  refine ((((submoduleInProof_6.F fun i q => ⟨vNeZero ((hs i).1 q), ((hs i).1 q).1, p1 i, dotProduct_neg (H.wt i) ν ▸ p3Impl i⟩).mono e fun _ _ => id).mul idealSpan_2
    ((W a2).mono le_rfl fun i a q => ⟨q.1, (subalgebraIff.1 q.2.1).1, q.2.2, mul_mem (powMemA hϖ (by rw [zzImpl _ q.2.1]; omega)) q.2.2⟩)).mul idealSpan_2
    (.mvPolynomialInProof_6 γ'.toTwoFamGenSymData a3 fun i p a q => ⟨vNeZero p, p.1, q, mul_mem (powMemA hϖ (neg_nonneg.2 (lo p))) q⟩)).mono (by omega) fun _ _ => id
theorem _root_.PureShimuraBounds.subalgebraInProof_2.existsIdealSpan : argInProof_2 (subgroupInProof · 4) SubringAddSubgroupCondition rfl := fun n l H σ R₀ hR sz => by
  have hT := subgroupBound hR sz
  obtain ⟨c, _, hc⟩ := existsSubgroupIsLocalRing σ hR sz
  refine ⟨c + 5, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ p hp k S h1 h2 h g hg j => ?_⟩
  obtain ⟨γ, b⟩ := hc c le_rfl ℤ_[p] (PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2
    (hp.out.coprime_iff_not_dvd.2 fun z => by have := hp.out.dvd_factorial.1 z; omega)))
  have : ∀ j, ∀ g ∈ G H Λ ⊤, ∃ s ∈ S, ForAllDataStdCondition (Ideal.span {(p : ℤ_[p]) ^ (j + 1)}) g s := fun j => by
    induction j with
    | zero => simpa using h
    | succ j ih => exact fun g hg => γ.existsIdealSpan (b Λ) hp.out (by omega) PadicInt.prime_p.not_unit h1 h2 j ih hg
  obtain ⟨s, a, e⟩ := this j g hg
  exact ⟨s, a, fun r t => Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ j.le_succ) (e r t)⟩
end PureShimura.ChevalleyGroups.Decompositions
namespace PureShimura.ChevalleyGroups
open Matrix PureShimura.L
open PureShimuraBounds.subalgebraInProof_2 (argInProof_2 subgroupInProof Sc subgroupBound existsSubgroupNatAbs existsSubgroupIsUnit existsSubgroupIsUnit_2 existsSubgroupIsUnit_3 existsIsUnitFactorial_6 submoduleMemPow)
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
open Decompositions (ProjectiveVarietiesCondition diagonalFMembershipDiagonal StdIsUnitSepKaData subringPadicAlgCl)
open ToMonoidHomUnderTheory (intermediateFieldInProof_12 AddMonoidAlgebraCondition)
theorem _root_.PureShimuraBounds.subalgebraInProof_2.primrecGtFactorial : argInProof_2 (subgroupInProof · 5) ToMonoidHomUnderTheory.DifferentiableAnalyticAtCondition rfl := fun n l H σ R₀ hR sz => by
  have hT := subgroupBound hR sz
  obtain ⟨c, _, c0, h1⟩ := existsSubgroupIsUnit σ sz hT.1
  obtain ⟨c', _ : c' ≤ subgroupInProof R₀ 4, -, h2⟩ := PureShimuraBounds.subalgebraInProof_2.aevalIff_3 n l H σ R₀ hR sz
  refine ⟨c + c', by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ F _ O ϖ natDegreeBound ok μ ν b m w1Impl w2Impl => ?_⟩
  obtain ⟨γ, δ⟩ := h1 _ le_self_add _ ok.mvPolynomialIdentity
  have γ' := γ.map O.toSubring.subtype
  have u : ∀ {ν ν'}, AddMonoidAlgebraCondition H Λ O.toSubring ϖ ν (H.finrankEqSubmodule ν' ϖ) → numberFieldHeight H Λ ν ν' := fun {ν ν'} h => by
    have k : ∀ {ν g}, AddMonoidAlgebraCondition H Λ O.toSubring ϖ ν g → ∃ η, numberFieldHeight H Λ η ν ∧ (∀ i, H.wt i ∈ Λ → 0 ≤ H.wt i → 0 ≤ H.wt i ⬝ᵥ η) ∧
        AddMonoidAlgebraCondition H Λ O.toSubring ϖ η g := by
      rintro ν _ ⟨k, k1Impl, k', k2Impl, rfl⟩
      obtain ⟨η, a, d⟩ := σ.mvPolynomialEqAdjoin Λ 1 ν
      obtain ⟨s, s1, s2⟩ := γ.mulIdentity_356 a
      obtain ⟨s', s3Impl, s4Impl, -⟩ := γ'.mulEqOne s1
      exact ⟨η, a, fun i p q => (em (H.wt i = 0)).elim (fun z => by simp [z]) fun z => d _ ⟨⟨i, rfl⟩, p, Decompositions.valuePos_14 q z⟩, _, mul_mem k1Impl s1, _,
        mul_mem s3Impl k2Impl, by rw [mul_assoc k s, s2]; simp only [mul_assoc, ← mul_assoc s, s4Impl, one_mul]⟩
    obtain ⟨η, a, p⟩ := k h
    obtain ⟨η', a', p'⟩ := k (ν := ν') ⟨1, one_mem _, 1, one_mem _, (by simp : H.finrankEqSubmodule ν' ϖ = _)⟩
    obtain rfl := (h2 Λ F O ϖ natDegreeBound (ok.le le_add_self) _ (gMembership (Decompositions.subringMembership_5 ν' ϖ))).unique p p'
    exact a.symm.trans a'
  obtain ⟨-, h, hm⟩ := natDegreeBound
  have : IsLocalRing O.toSubring := inferInstanceAs (IsLocalRing O)
  have m1 := fun i => (abs_le.1 (m i)).2
  have nb := fun ν g => γ.mulLePow_8 (Λ := Λ) (g := g) δ h (fun a p => by
    obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.1 (hm.le p)
    exact (Units.inv_mul_cancel_left ϖ z.1).symm ▸ z.2) m1 ν
  obtain ⟨μ', a1, k, a2, y, a3, a4Impl⟩ := nb (-ν) _ w2Impl
  have mvPolynomialInProof : H.finrankEqSubmodule ν ϖ * k * H.finrankEqSubmodule (-ν) ϖ ∈ submonoidInProof_2 H ν Λ O.toSubring ϖ :=
    intermediateFieldIffIsAlgebraic_2.2 ⟨by simpa only [neg_neg] using a2.2, k, a2.1, by rw [mul_assoc, mulEqOne_24, mul_one]⟩
  obtain ⟨r, r1, r2, addBound⟩ := γ'.mulIdentity_703 mvPolynomialInProof
  have ackBound_2 : r * b * H.finrankEqSubmodule ν ϖ = H.finrankEqSubmodule (ν + μ') ϖ * y := by
    rw [← singleEqMul, ← one_mul (_ * y), ← addBound, mul_assoc r, mul_assoc r, mul_assoc (_ * k), ← mul_assoc (H.finrankEqSubmodule (-ν) ϖ), ← mul_assoc (H.finrankEqSubmodule (-ν) ϖ),
      mulEqOne_24, one_mul, mul_assoc _ k, ← mul_assoc k, ← a4Impl, ← mul_assoc (H.finrankEqSubmodule ν ϖ), ← mul_assoc (H.finrankEqSubmodule ν ϖ), Decompositions.powIdentity_13, one_mul]
  obtain ⟨μ'', b1Impl, t, b2Impl, z, b3Impl, b4Impl⟩ := nb (ν + μ') (r * b) (by
    obtain ⟨k, k1Impl, k', k2Impl, rfl⟩ := w1Impl
    exact ⟨_, mul_mem r1.1 k1Impl, k', k2Impl, by simp only [mul_assoc]⟩)
  have q : ∀ {η t z}, t ∈ submonoidInProof_2 H (ν + μ') Λ O.toSubring ϖ → r * b = t * H.finrankEqSubmodule η ϖ * z →
      ∃ y ∈ G H Λ O.toSubring, z * H.finrankEqSubmodule ν ϖ = H.finrankEqSubmodule (ν + μ' - η) ϖ * y := fun {η t z} p e => by
    obtain ⟨t', t1, -, t2⟩ := γ'.mulIdentity_703 p
    obtain ⟨-, y', y1Impl, y2⟩ := intermediateFieldIffIsAlgebraic_2.1 t1
    refine ⟨_, mul_mem y1Impl a3, ?_⟩
    rw [sub_eq_neg_add, ← singleEqMul, mul_assoc, ← mul_assoc _ y', ← y2, mul_assoc t', ← ackBound_2, e]
    simp only [← mul_assoc t', ← mul_assoc (H.finrankEqSubmodule (-η) ϖ), t2, mulEqOne_24, one_mul]
  obtain ⟨y', y1Impl, y2⟩ := q b2Impl b4Impl
  obtain ⟨y'', hRLeY, maxInProof, -⟩ := γ'.mulEqOne y1Impl
  obtain ⟨s, s1, s2⟩ := γ.mulIdentity_356 (σ.evalGt_15 (Λ := Λ) (ν := ν + μ') (σ.rangeMembershipStd (p := (· ≤ 1)) a1.symm m1) (σ.rangeMembershipStd (p := (· ≤ 1)) b1Impl.symm m1)
    ((add_sub_cancel_right ν μ').symm ▸ u ⟨z, b3Impl, y'', hRLeY, by rw [y2, mul_assoc, maxInProof, mul_one]⟩))
  obtain ⟨s', s3Impl, s4Impl, -⟩ := γ'.mulEqOne (biSupMonoComapLe inf_le_left s1)
  have pointSubmoduleLePow : r * b = t * s * H.finrankEqSubmodule μ' ϖ * (s' * z) := by rw [b4Impl, mul_assoc t s, s2]; simp only [mul_assoc, ← mul_assoc s, s4Impl, one_mul]
  have phiInProof := mul_mem b2Impl (evalGtLeSubmonoid s1)
  exact ⟨μ', _, _, _, γ.mulIdentity_356 a1, mvPolynomialInProof, phiInProof, intermediateFieldIffIsAlgebraic_2.2 ⟨mul_mem s3Impl b3Impl, by simpa only [add_sub_cancel_right] using q phiInProof pointSubmoduleLePow⟩, by
    rw [mul_assoc _ (t * s), mul_assoc, ← pointSubmoduleLePow, ← mul_assoc, r2, one_mul]⟩
open Polynomial in
theorem _root_.PureShimuraBounds.subalgebraInProof_2.normLeAdd : argInProof_2 (subgroupInProof · 5) ToMonoidHomUnderTheory.SubalgebraForAllDataCondition rfl := fun n l H σ R₀ hR sz => by
  have hT := subgroupBound hR sz
  obtain ⟨c, _, c0, h1⟩ := existsSubgroupIsUnit σ sz hT.1
  obtain ⟨c', _ : c' ≤ subgroupInProof R₀ 4, -, h2⟩ := PureShimuraBounds.subalgebraInProof_2.subgroupInProof_55 n l H σ R₀ hR sz
  refine ⟨c + 2 * c', by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ F _ O ϖ h ok ν k kl => ?_⟩
  have γ := (h1 _ le_self_add _ ok.unit').1
  have t2 := (γ.map (C : F →+* F[X])).two
  obtain ⟨s, s1, s2, t, t1, rfl⟩ := h2 Λ F O ϖ h (ok.le (by omega)) ν k kl.1 kl.2
  clear kl
  have cm : ∀ a ∈ O, C a ∈ (mapRingHom O.subtype).range := fun a p => ⟨C ⟨a, p⟩, map_C _⟩
  have inlInProof : 1 - X ∈ (mapRingHom O.subtype).range := sub_mem (one_mem _) ⟨X, map_X _⟩
  suffices ∃ B : FlipCondition n F[X], (∀ i j, (B i j).natDegree ≤ 2 * s.length) ∧ (evalRingHom 0).mapMatrix B = (s.map fun p => x H p.1 p.2).prod * t ∧
      (evalRingHom 1).mapMatrix B = t ∧ B ∈ submonoidInProof_2 H ν Λ (mapRingHom O.subtype).range (Units.map (C : F →+* F[X]).toMonoidHom ϖ) from
    let ⟨B, a, b, d, e⟩ := this; ⟨B, fun i j => (a i j).trans (by omega), b, (show B.map (eval 1) = t from d).symm ▸ t1, e⟩
  clear s1
  induction s with
  | nil =>
    refine ⟨(C : F →+* F[X]).mapMatrix t, by simp, by ext; simp, by ext; simp, evalGtLeSubmonoid (gMembership ?_)⟩
    exact (maxBound fun ν u a b => Submonoid.mem_comap.2 (mapMatrixEqUnits C ν u ▸ submonoidSubsetClosureMem ν (cm _ a) (cm _ b)) : _ ≤ (T H _).comap (C : F →+* F[X]).mapMatrix) t1
  | cons p s ih =>
    obtain ⟨⟨p1, p2, p3Impl, primrecGtPair⟩, s2⟩ := List.forall_mem_cons.1 s2
    obtain ⟨B, b1Impl, b2Impl, b3Impl, b4Impl⟩ := ih s2
    refine ⟨x H p.1 (C p.2 * (1 - X)) * B, fun i j => (congrArg natDegree Matrix.mul_apply).trans_le
      (natDegree_sum_le_of_forall_le _ _ fun a _ => natDegree_mul_le.trans ?_),
      by rw [map_mul, mapMatrixIdentity_3 _ t2, b2Impl]; simp [mul_assoc], by rw [map_mul, mapMatrixIdentity_3 _ t2, b3Impl]; simp [oneIdentity_9],
      mul_mem (submonoidMembership_4 p1 p2 (mul_mem (cm _ p3Impl) inlInProof) (by rw [← mul_assoc, ← map_zpow]; exact mul_mem (C_mul (R := F) ▸ cm _ primrecGtPair) inlInProof)) b4Impl⟩
    have e : x H p.1 (C p.2 * (1 - X)) i a = C ((1 : FlipCondition n F) i a) + C (p.2 * (ad H.L F (Pi.single p.1 1)) i a) * (1 - X) +
        C (Ring.inverse 2 * p.2 ^ 2 * ((ad H.L F (Pi.single p.1 1)) ^ 2) i a) * (1 - X) ^ 2 := by
      have : (Ring.inverse 2 : F[X]) = C (Ring.inverse 2) := t2.mul_left_cancel (by
        rw [Ring.mul_inverse_cancel _ t2, ← map_ofNat C 2, ← map_mul, Ring.mul_inverse_cancel _ γ.two, map_one])
      simp only [x, derivativeEqCoeff, pow_two (Matrix.map _ _), Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, map_apply, smul_eq_mul, this, map_mul, map_sum,
        map_intCast, map_pow, one_apply, apply_ite C, map_one, map_zero]
      ring
    have : (x H p.1 (C p.2 * (1 - X)) i a).natDegree ≤ 2 := by rw [e]; compute_degree
    have := b1Impl a j
    rw [List.length_cons]; omega
end PureShimura.ChevalleyGroups
