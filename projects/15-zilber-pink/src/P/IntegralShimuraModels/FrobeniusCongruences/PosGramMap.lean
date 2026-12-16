import P.IntegralShimuraModels.FrobeniusCongruences.DetBound
import P.IntegralShimuraModels.FrobeniusCongruences.ToSubringCastHom

set_option autoImplicit false
noncomputable section
namespace PureShimura.NumberFieldValuationCondition_2.X
open Matrix PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof PureShimura.IntegralExpansions PureShimura.HeckeFrobenius PureShimura.L PureShimura.FrobeniusCongruences.addSubgroupLam
open matrixInProof_3 (valuationSubringInProof DenEqvCondition Eqv DimFinrankCondition isAlgebraicIff idealEqFinrank)

theorem posGramMap {F : ℕ → ℕ} {𝒮 : EvenAevalIdentityValuationData} (grImpl : PureShimuraBounds.submoduleCompletion F) (f3Impl : AdelicGaloisAction.hscalarImpl) (topSubmodule : ValuationPrimesSubmoduleCondition) (topEquivFin : ZModPrimeCondition) (c3Impl : PrimeZModCondition_9) (normIff : PureShimuraBounds.M.ValuationPrimesSubmoduleCondition F) (nb : PureShimuraBounds.M.mulIdentityEqMatrix F)
    (tor : PureShimuraBounds.M.TorsionPointsIsOfFinAddOrder F) : PureShimuraBounds.M.IsHomogeneousAevalCondition (PureShimuraBounds.casesZero F) 𝒮 := fun D 𝔱 ρ C M T o m R submoduleInProof_2 zzImpl => by
  classical
  have one := submoduleInProof_2.1
  have is := zzImpl.is
  obtain ⟨sd, -, mulMemToSubmodule, -⟩ := zzImpl.sz
  obtain ⟨M0, M3Impl, CoreConditionGeneralPosition⟩ := id mulMemToSubmodule
  have tiImpl := one.2.1
  obtain ⟨E, E', t, i, rangeNatDegree_23, hTor, cardInProof_2, dg⟩ := xEqDiagonal ρ
  have hCastEqDiagonal := dg _ _ ρ.cenImpl.2.2
  have dq : ∀ {S : Subring ℂ} {X : FlipCondition D.n ℂ} {l : _ → ℂ}, ColDetAbsoluteValueColData S E → ColDetAbsoluteValueColData S E' → (∀ j, X *ᵥ ρ.e j = l j • ρ.e j) → ColDetAbsoluteValueColData S X → ∀ j, l j ∈ S :=
    fun a a' e h j => t.apply_symm_apply j ▸ (diagonalIff i a a').1 (dg _ _ e ▸ h) (t.symm j)
  have := grImpl.subMemSubmodule sd.1
  have n0 : D.n ≤ R := sd.2.1.1
  have nn : Fintype.card (Fin D.n) ≤ R := (Fintype.card_fin _).trans_le n0
  have toNNRealInProof : ∀ x y, PureShimuraBounds.IsAlgebraicSubringCondition R (E x y) := fun x y => cardInProof_2 x y ▸ submoduleInProof_2.2.2.1 _ (x, ())
  have hToNNRealIdentity_2 := grImpl.instInvMatrix toNNRealInProof i nn
  have mulBoundInProof : ∀ σ, PureShimuraBounds.IsAlgebraicSubringCondition (F (F (F R))) (ρ.a σ) := fun σ => by
    have := grImpl.valuationSubringGtMul (grImpl.valuationSubringGtMul hToNNRealIdentity_2 (E' := idealEqFinrank (isAlgebraicIff ρ.ω)) (fun x y => (PureShimuraBounds.M.pNeNatDegree_3 (submoduleInProof_2.2.2.2 x y)).up) (by omega)) (fun x y => (toNNRealInProof x y).up) (by omega)
      (by omega) (t.symm (σ, 0)) (t.symm (σ, 0))
    rwa [castIdentity, hCastEqDiagonal, ← mul_assoc, ← mul_assoc, i, one_mul, mul_assoc, i, mul_one, diagonal_apply_eq, Function.comp, t.apply_symm_apply] at this
  have mv : ∀ {p} {v : valuationSubringInProof p} {b z}, p.Prime → PureShimuraBounds.IsAlgebraicSubringCondition b z → b < p → z ∈ v.V := fun hp h o => PureShimuraBounds.M.isFractionRingIsAlgebraicIffMem h _ hp o _ (valuationSubringInProof.lt _)
  have fr : ∀ p (v : valuationSubringInProof p), p.Prime → PureShimuraBounds.casesZero F R < p → (M < p ∧ ColDetAbsoluteValueColData v.V.toSubring E ∧ ColDetAbsoluteValueColData v.V.toSubring E') ∧ (isKillingDistinct D.L ℂ).det⁻¹ ∈ v.V ∧
      ∀ σ δ, DimFinrankCondition v 𝔱 M (ρ.e (σ, 1)) δ → δ ∈ ρ.H v.V p M σ := fun p v hp l => ⟨⟨by omega, fun x y => mv hp (toNNRealInProof x y) (by omega),
    fun x y => mv hp (hToNNRealIdentity_2 x y) (by omega)⟩, mv hp (PureShimuraBounds.AckLeAckLtAckRightTheory.subringFderivIdentity (grImpl.analyticAtGtDet (PureShimuraBounds.M.ofNatLeAbsSumLeSumAbs grImpl sd) (by omega))) (by omega), fun σ δ h => by
      simpa using (nb D 𝔱 ρ M R sd submoduleInProof_2 mulMemToSubmodule p hp (by omega) _ v.lt σ).2 v.lt 1 1 1 δ (Nat.coprime_one_left p) (mulOneMatrix one_pos) (mul_one 1)
        (.one_left _) (by simpa using h)⟩
  obtain ⟨ν, nu⟩ : ∃ ν : T.G →* FlipCondition D.n ℂ, ∀ g, ν g = idealEqFinrank (o.mat g) := ⟨(Rat.castHom ℂ).mapMatrix.toMonoidHom.comp o.mat, fun _ => rfl⟩
  choose d₀ hk using fun g => (o.inj.2 _).1 ⟨g, rfl⟩
  have auxTerm : ∀ g, o.mat g⁻¹ = (o.mat g)⁻¹ := fun g => (inv_eq_right_inv (by rw [← map_mul, mul_inv_cancel, map_one])).symm
  have lv : ∀ g, g ∈ m.Γ ↔ ∃ γ ∈ D.subMembership M, o.mat g = isAlgebraicIff γ.1 := fun g => by simpa using is.subMembership g
  have ex : ∀ s ∈ algebraMapIffMul '' (D.subMembership M : Set (memPts D.n)), ∃ g ∈ m.Γ, ν g = idealEqFinrank s := by
    rintro _ ⟨γ, h, rfl⟩
    obtain ⟨g, e⟩ := (o.inj.2 _).2 ⟨1, subMembershipAddIff h⟩
    exact ⟨g, (lv g).2 ⟨γ, h, e⟩, (nu g).trans (congrArg idealEqFinrank e)⟩
  have ΓK : ∀ S, m.Γ ≤ K ν S := fun S =>
    have : ∀ g ∈ m.Γ, ColDetAbsoluteValueColData S (ν g) := fun g h => by obtain ⟨γ, -, e⟩ := (lv g).1 h; rw [nu, e]; exact castInProof_12 _
    fun g h => ⟨this g h, this _ (inv_mem h)⟩
  have op : ∀ S (c : ℕ), 0 < c → m.Γ ⊓ J ν S c ∈ T.Op := fun S c c0 => (o.op _).2 ⟨M * c, mul_pos M0 c0, fun g γ h e => by
    obtain ⟨a, b⟩ := ((canonicalHeights D _).1 γ).1 h
    have q := (lv g).2 ⟨γ, Subgroup.subset_closure ⟨a, AdelicGaloisAction.expSym_4 (dvd_mul_right _ _) b⟩, e⟩
    choose Y z using AdelicGaloisAction.expSym_4 (dvd_mul_left c M) b
    refine ⟨q, ΓK S q, _, castInProof_12 (of Y), ?_⟩
    rw [nu, e, castIdentity, castIdentity, ← sub_eq_iff_eq_add']
    ext x y
    simpa [one_apply] using congrArg (Int.cast : ℤ → ℂ) (z x y)⟩
  have finrankEqProd : ∀ S c, c ∈ S → ((m.Γ ⊓ J ν S c).subgroupOf m.Γ).Normal := fun S c h =>
    ⟨fun a b g => ⟨(g * a * g⁻¹).2, mulMembership_19 h (ΓK S g.2) b.2⟩⟩
  have subalgebraInProof_15 : ∀ {p} {v : valuationSubringInProof p} {g}, (isKillingDistinct D.L ℂ).det⁻¹ ∈ v.V → ColDetAbsoluteValueColData v.V.toSubring (idealEqFinrank (o.mat g)) → g ∈ K ν v.V.toSubring :=
    fun k h => ⟨nu _ ▸ h, by rw [nu, auxTerm]; exact detIdentity_3 k (hk _) h⟩
  let Z : Subgroup T.G := ⟨⟨⟨{g | Commute (o.mat g) (isAlgebraicIff ρ.ω)}, fun a b => by simpa using Commute.mul_left a b⟩, by simp⟩,
    fun {g} a => show Commute _ _ from auxTerm g ▸ completionEqU (hk g) a⟩
  let Y : Subgroup T.G := ⟨⟨⟨{g | ∀ a ∈ 𝔱, o.mat g *ᵥ a = a}, fun a b x h => by rw [map_mul, ← mulVec_mulVec, b x h, a x h]⟩, by simp⟩,
    fun {g} a x h => by conv_lhs => rw [← a x h, mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, one_mulVec]⟩
  have finrankEqSubmodule : ∀ {g} {l : _ → ℂ}, (∀ j, idealEqFinrank (o.mat g) *ᵥ ρ.e j = l j • ρ.e j) → ∀ N j, idealEqFinrank (o.mat (g ^ N)) *ᵥ ρ.e j = l j ^ N • ρ.e j :=
    fun e N j => by rw [← nu, map_pow, nu]; exact powIdentity_145 (e j) N
  intro r hr pderivGt W lw _ equivPerm
  obtain ⟨w, rfl⟩ : ∃ w : valuationSubringInProof r, w.V = W := ⟨⟨W, lw⟩, rfl⟩
  have tr : ∀ h, Cc 𝔱 h → ∃ δ, DimFinrankCondition w 𝔱 M h δ :=
    tor D _ 𝔱 M R ⟨sd, one.1, sd.2.2, submoduleInProof_2.2.1⟩ M0 CoreConditionGeneralPosition r hr (by omega) _ lw lw (PureShimuraBounds.M.withReducibleLeRfl_5 equivPerm (by omega))
  obtain ⟨⟨hLeTransIdentity_32, b, b'⟩, kroneckerMapEqTrace, mulLePow_8⟩ := fr r w hr pderivGt
  have c0 := m.op.2 _ (op w.V.toSubring r hr.pos)
  have c1 : (m.Γ ⊓ J ν w.V.toSubring r).relIndex m.Γ ≤ r ^ (D.n * D.n) := by
    have := Fact.mk hr
    choose γ _ e using fun g : m.Γ => (lv g).1 g.2
    refine (Nat.card_le_card_of_injective (fun q (x : Fin D.n × Fin D.n) => (((γ q.out).1 x.1 x.2 : ℤ) : ZMod r)) fun q q' h =>
      Quotient.out_equiv_out.1 (QuotientGroup.leftRel_apply.2 ?_)).trans_eq (by simp)
    choose Y z using fun x y => (ZMod.intCast_eq_intCast_iff_dvd_sub ..).1 (congrFun h (x, y))
    have f : ν q'.out = ν q.out + (r : ℂ) • idealEqFinrank (isAlgebraicIff (of Y)) := by
      rw [nu, nu, e, e, castIdentity, castIdentity, castIdentity, ← sub_eq_iff_eq_add']
      ext x y
      simpa using congrArg (Int.cast : ℤ → ℂ) (z x y)
    exact ⟨(q.out⁻¹ * q'.out).2, ΓK _ (q.out⁻¹ * q'.out).2, _, (ΓK _ q.out.2).2.mul (castInProof_12 (of Y)), show ν (q.out.1⁻¹ * q'.out.1) = _ by
      rw [map_mul, f, mul_add, ← map_mul, inv_mul_cancel, map_one, mul_smul_comm]⟩
  refine PureShimuraBounds.M.impMulPos (PureShimuraBounds.M.impPrimeGt (PureShimuraBounds.M.coprimeGtCoprimeLt (PureShimuraBounds.casesZero F r))) (fun p v hp pl δ Δ hΔ hδ => ?_) le_rfl
  have := grImpl.subMemSubmodule (R := r) (show 65536 ≤ r by omega)
  have := grImpl.mul R n0 n0
  have := grImpl.pow r (a := r) (c := D.n * D.n)
  have pr : r < p := by omega
  have pc := c1.trans_lt (show _ < p by omega)
  obtain ⟨⟨pM, a, a'⟩, k, matInProof_20⟩ := fr p v hp (by omega)
  have u := fun σ τ => mv (v := v) hp (PureShimuraBounds.AckLeAckLtAckRightTheory.subringFderivIdentity (grImpl.leSuccSubring (mulBoundInProof σ) (mulBoundInProof τ))) (by omega)
  have sp : ∀ j (A B : FlipCondition D.n ℂ), (∀ s ∈ algebraMapIffMul '' (D.subMembership M : Set (memPts D.n)), ColDetAbsoluteValueColData v.V.toSubring (A * idealEqFinrank s * B)) →
      ColDetAbsoluteValueColData v.V.toSubring (A * idealEqFinrank (ad D.L ℚ (Pi.single j 1)) * B) := fun j A B h x y => by
    obtain ⟨S, c, m, q⟩ := normIff D M R sd mulMemToSubmodule tiImpl j
    rw [q, show idealEqFinrank (∑ γ ∈ S, c γ • algebraMapIffMul γ) = ∑ γ ∈ S, (c γ : ℂ) • idealEqFinrank (algebraMapIffMul γ) from (map_sum (Rat.castHom ℂ).mapMatrix _ _).trans
      (Finset.sum_congr rfl fun γ _ => Matrix.ext fun _ _ => Rat.cast_mul _ _), Finset.mul_sum, Finset.sum_mul, Matrix.sum_apply]
    refine sum_mem fun γ w => ?_
    rw [mul_smul_comm, smul_mul_assoc]
    exact (h _ ⟨γ, (m γ w).1, rfl⟩).smul (mv hp (PureShimuraBounds.M.pNeNatDegree_3 (m γ w).2) (by omega)) x y
  have co := (Nat.coprime_primes hr hp).2 pr.ne
  have countableMvPolynomial := (Nat.coprime_of_lt_prime M0.ne' pM hp).symm
  have dualInProof_5 := fun j => pow_mem (natCast_mem w.V.toSubring r) j
  have ixImpl : ∀ j, subringInProof m (m.Γ ⊓ J ν w.V.toSubring (r ^ j)) ∧ ¬ p ∣ (m.Γ ⊓ J ν w.V.toSubring (r ^ j)).relIndex m.Γ := fun j => by
    have q := op w.V.toSubring _ (pow_pos hr.pos j)
    rw [Nat.cast_pow] at q
    have := finrankEqProd _ _ (natCast_mem w.V.toSubring r)
    exact ⟨⟨q, inf_le_left, finrankEqProd _ _ (dualInProof_5 j)⟩, fun d => (hp.dvd_mul.1 (comapDistinct hp (finrankEqProd _ _ (dualInProof_5 j)) (m.op.2 _ q) (fun γ h => ⟨pow_mem h _, by
      rw [pow_mul]; exact powMembership_17 (((m.Γ ⊓ J ν w.V.toSubring r).subgroupOf m.Γ).pow_index_mem ⟨γ, h⟩).2 j⟩) d)).elim
        (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero c0) pc) fun d => Nat.not_dvd_of_pos_of_lt hr.pos pr (hp.dvd_of_dvd_pow d)⟩
  have hMat_2 : m.Γ ≤ Δ ⊓ Z := fun g h => by
    obtain ⟨γ, h, e⟩ := (lv g).1 h
    exact ⟨(hΔ g).2 (e ▸ ⟨⟨0, subMembershipAddIff h⟩, matrixEqOne_5 ▸ eqvInProof_9 (((canonicalHeights D M).1 γ).1 h).2⟩), show Commute _ _ from
      e ▸ (mulIdentity_7 ..).symm.trans ((congrArg isAlgebraicIff (mulIdentity_85 f3Impl M3Impl h ρ.cenImpl.2.1)).trans (mulIdentity_7 ..))⟩
  have valuationLePow : ∀ η ∈ Δ ⊓ Z, ∃ j, ColDetAbsoluteValueColData w.V.toSubring ((r : ℂ) ^ j • ν η) ∧ ColDetAbsoluteValueColData w.V.toSubring ((r : ℂ) ^ j • ν η⁻¹) := fun η h =>
    ((hΔ η).1 h.1).1.imp fun j h => by rw [nu, nu, auxTerm, ← Nat.cast_pow]; exact ⟨addIffCast h, addIffCast (addIff h)⟩
  have hMat := fun i => matInProof_20 _ _ (hδ i).1
  have derivationAddSubmonoid_2 := fun i => subringInProof_76 (v := w) hr co.symm (hMat i).1
  have hSubalgebraIdentity_19 := fun i => subalgebraInProof_15 kroneckerMapEqTrace ((derivationAddSubmonoid_2 i).le subringLeToSubring_2)
  choose x hx x1 x2Impl using fun i => mulIdentity_490 ρ (hMat i).1 (hδ i).1.2.1
  have lm : ∀ σ, ∀ η ∈ Δ ⊓ Z, ∀ β, SubalgebraMatrixCondition_2 ρ v σ (o.mat β) → SubalgebraMatrixCondition_2 ρ v σ (o.mat (η * β)) := fun σ η h β ⟨⟨d, c, e⟩, f, n⟩ => by
    obtain ⟨j, q⟩ := ((hΔ η).1 h.1).1
    have z := subalgebraInProof_15 k ((subringInProof_76 hp (co.pow_left j) q).le subringLeToSubring_2)
    refine ⟨⟨_, (co.pow_left j).mul_left c, by rw [map_mul, mul_assoc]; exact mulApplyOfRealAdd q e⟩, ?_,
      fun y => n (nu _ ▸ ((mul_mem_cancel_left z).1 (subalgebraInProof_15 k y)).1)⟩
    rw [map_mul, castEqMatrix, ← mul_assoc, castIdentity_7 h.2, mul_assoc, ← nu η]; exact z.1.mul f
  have varLocalHeight : ∀ {σ β}, β ∈ ρ.H v.V p M σ → SubalgebraMatrixCondition_2 ρ v σ β := fun h => ⟨⟨1, p.coprime_one_left, (one_mul p).symm ▸ h.1⟩, (eqvIff.1 h).2.2.2⟩
  have key : ∀ i β, o.mat β ∈ ρ.H v.V p M (ρ.J (Fin.cast o.can.2 i)) → ∀ η ∈ Δ ⊓ Z, ∀ j, ∃ γ ∈ m.Γ ⊓ J ν w.V.toSubring (r ^ j),
      β * (γ * η) * β⁻¹ ∈ Δ ⊓ Z := fun s β h η g j => by
    obtain ⟨S, subalgebraInProof_5, s1, s2, s3Impl⟩ := logLeFinrank ρ k topEquivFin c3Impl i hCastEqDiagonal a a' u hp (hr.two_le.trans_lt pr).ne' (ρ.J (s.cast o.can.2))
    choose! y hy using fun s (h : ∃ β : T.G, subalgebraInProof_5 (o.mat β) s) => h
    have q := varLocalHeight (auxTerm β ▸ eqvIffEqvMem k h)
    obtain ⟨γ, c, z⟩ := injectivePolynomial (P := K ν v.V.toSubring) (𝓗 := {β | SubalgebraMatrixCondition_2 ρ v _ (o.mat β)}) hp (fun β h => ⟨fun γ g => lm _ _ (hMat_2 g) β h,
      by_contra fun n => h.2.2 (toSubringInProof_5 k (hk β) fun j => sp j _ _ fun s c => by
        obtain ⟨g, c, e⟩ := ex s c
        rw [← e, ← auxTerm, ← nu, ← nu, ← map_mul, ← map_mul]
        exact (not_not.1 fun z => n ⟨g, c, z⟩).1)⟩) (Finset.card_image_le.trans s1) (fun β h =>
      let ⟨s, c, e⟩ := s2 _ h; ⟨_, Finset.mem_image_of_mem y c, subalgebraInProof_15 k (by rw [map_mul, auxTerm]; exact s3Impl _ _ s (hy s ⟨β, e⟩) e)⟩)
      (fun N n e => (hδ s).2 N ((T.up _ (op v.V.toSubring _ (mul_pos hp.pos hp.pos))).1 N fun γ g => (e γ g.1).2 fun β ⟨⟨d, c, f⟩, _⟩ => by
        simpa using (mulMembership_20 (η := β⁻¹) (g := γ) (one_mem _) (by rw [nu, auxTerm]; exact toSubringInProof_7 hp c (addIff f))
          (by rw [inv_inv, nu]; exact toSubringInProof_7 hp c f) (by simpa using g.2)).1) n fun γ g g' => by
        have z := (e γ g').1 g _ (varLocalHeight (hMat s))
        obtain ⟨γ', c, f⟩ := (lv γ).1 g'
        have q := mulMembership_6 f3Impl M3Impl c (hMat s)
        rw [← f, ← map_mul] at q
        obtain ⟨γ', c, f⟩ := ratLog hp countableMvPolynomial (j := 1) (j' := 1) ((pow_one p).symm ▸ (hMat s).1) ((pow_one p).symm ▸ q.1)
          (eqvE (hMat s).2.1 (eqvInProof q.2.1)) (by rw [← auxTerm, ← map_mul, ← nu, ← mul_assoc]; exact z.1)
          (by rw [← auxTerm, ← map_mul, ← nu]; simpa [mul_assoc] using z.2)
        exact (lv _).2 ⟨γ', c, by rw [mul_assoc, map_mul, f, auxTerm, ← mul_assoc, mulEqOne_2 (hk _), one_mul]⟩)
      (ixImpl j).1.2.2 (ixImpl j).2 _ q _ (lm _ _ g _ q)
    have g' := mul_mem (hMat_2 c.1) g
    refine ⟨γ, c, (hΔ _).2 ?_, Z.mul_mem (Z.mul_mem h.2.2.1 g'.2) (Z.inv_mem h.2.2.1)⟩
    rw [map_mul, map_mul, auxTerm]
    refine aevalEqRange (v := v) hp countableMvPolynomial hr h.1 ((hΔ _).1 g'.1) ?_
    rw [← auxTerm, ← map_mul, ← map_mul, ← nu]
    simpa only [inv_inv, mul_assoc] using z.1
  refine ⟨Δ ⊓ Z, inf_le_left, K ν w.V.toSubring, fun j => J ν w.V.toSubring (r ^ j), ⟨le_antisymm (fun g h => ?_) (le_inf hMat_2 (ΓK _)), hSubalgebraIdentity_19,
    ⟨antitone_nat_of_succ_le fun j => pow_succ (r : ℂ) j ▸ mulBoundInProof_18 (natCast_mem _ r), fun j => ⟨fun _ h => h.1, fun _ k _ => mulMembership_19 (dualInProof_5 j) k⟩⟩,
    fun s η h => ⟨key s _ (hMat s) η h, (key s _ (auxTerm _ ▸ eqvIffEqvMem k (hMat s)) η h 0).imp fun γ c => ⟨c.1.1, by simpa using c.2⟩⟩,
    fun η h j => let ⟨c, e, e'⟩ := valuationLePow η h; ⟨c + c + j, fun g q => mulMembership_20 (dualInProof_5 j) e e' (by rwa [← pow_add, ← pow_add])⟩, fun j => ?_,
    fun η h η' h' N inlInr_2 => ?_, fun s N inlInr_2 => by_contra fun n => ?_⟩, ixImpl⟩
  · obtain ⟨⟨j, q⟩, e⟩ := (hΔ g).1 h.1.1
    obtain ⟨γ, c, f⟩ := ratLog hr (Nat.coprime_of_lt_prime M0.ne' hLeTransIdentity_32 hr).symm (j := 0) (mulOneMatrix one_pos) q (eqvInProof e)
      (by rw [inv_one, one_mul, ← nu]; exact h.2.1) (by rw [mul_one, ← auxTerm, ← nu]; exact h.2.2)
    exact (lv g).2 ⟨γ, c, f.trans (one_mul _)⟩
  · choose N inlInr_2 e using fun s => powMemSubmodule_2 hr (hSubalgebraIdentity_19 s) (nu _ ▸ derivationAddSubmonoid_2 s)
    refine ⟨(∏ s, N s) * r ^ j, mul_pos (Finset.prod_pos fun s _ => inlInr_2 s) (pow_pos hr.pos j), fun s => ?_⟩
    obtain ⟨c, f⟩ := Finset.dvd_prod_of_mem N (Finset.mem_univ s)
    rw [f, pow_mul, pow_mul]
    exact powMembership_17 (pow_mem (e s) c) j
  · obtain ⟨c, c1, c2⟩ := valuationLePow η h
    obtain ⟨c', c3Impl, -⟩ := valuationLePow η' h'
    have totalDegreeGt := fun s j => pow_mem (dq rangeNatDegree_23 hTor (hx s) (algebraicNumbersToSubalgebra _) j) N
    choose κ hκ using fun z : _ × _ × _ => rNeDistBound hr w (AlgebraicNumbersImpl.inv_mem (AlgebraicNumbersImpl.sub_mem (totalDegreeGt z.1 z.2.1) (totalDegreeGt z.1 z.2.2)))
    refine ⟨∑ z, κ z + (c' + c), fun γ g s e q j l z => ?_⟩
    have off : ∀ y y', y ≠ y' → (E' * ν s * E) y y' ∈ w.V := fun y y' n => by
      have gen : ∀ {A : FlipCondition D.n ℂ} {l : _ → ℂ}, (∀ j, A *ᵥ ρ.e j = l j • ρ.e j) → l (t y) ≠ l (t y') →
          (E' * ν s * E) y y' = (l (t y) - l (t y'))⁻¹ * (E' * (A * ν s - ν s * A) * E) y y' := fun f n => by
        rw [dg _ _ f, mul_sub, sub_mul, Matrix.sub_apply, isAlgClosedIsLocalRing i, fderivEqZero i, mul_comm _ (_ ∘ t <| y'), ← sub_mul]
        exact (inv_mul_cancel_left₀ (sub_ne_zero.2 n) _).symm
      by_cases f : (t y).1 = (t y').1
      · obtain ⟨j, f⟩ : ∃ j, x j (t y) ^ N ≠ x j (t y') ^ N := by_contra fun z => castSubMulVec ρ tiImpl _ _ (fun j => finrankEqSubmodule (hx j) (N * 2))
          (fun j => ⟨j.cast o.can.2.symm, fun c => powNeOne ρ (hδ _).1 (hx _) (by omega)⟩) (t y).1 fun j c => (pow_mul _ _ _).trans
            (triImpl (f := fun c => x j ((t y).1, c) ^ N) (by simp [x1]) (by simp [← mul_pow, x2Impl]) (fun q => n (t.injective (Prod.ext f q)))
              ((not_not.1 (not_exists.1 z j)).trans (by rw [f])) c)
        obtain ⟨-, X, q1Impl, q2Impl⟩ := q j
        obtain ⟨c₀, q3Impl⟩ := Nat.exists_eq_add_of_le (Finset.single_le_sum (f := κ) (fun _ _ => zero_le) (Finset.mem_univ (j, t y, t y')))
        have := mul_mem (hκ (j, t y, t y')) ((b'.mul ((q1Impl.mul (((c3Impl.mul (ΓK _ g).1).mul c1).mul (pow_mem (hSubalgebraIdentity_19 j) N).1)).smul (dualInProof_5 c₀))).mul b y y')
        rw [gen (finrankEqSubmodule (hx j) N) f, ← nu, ← map_mul, show δ j ^ N * s = δ j ^ N * s * (δ j ^ N)⁻¹ * s⁻¹ * (s * δ j ^ N) by group, map_mul, q2Impl,
          add_mul, one_mul, map_mul, add_sub_cancel_left, e, map_mul, map_mul, q3Impl]
        simp only [smul_mul_assoc, mul_smul_comm, Matrix.smul_apply, smul_eq_mul] at this ⊢
        convert this using 1; ring
      · rw [gen ρ.cenImpl.2.2 (ρ.cenImpl.1.ne f), ← castIdentity, nu, ← castEqMatrix, ← castEqMatrix,
          (show Commute (o.mat s) _ from (e ▸ mul_mem (mul_mem h' (hMat_2 g)) h : s ∈ Δ ⊓ Z).2).eq]
        simp
    obtain ⟨y, hy, -⟩ := mulIdentity_490 ρ (hk _) (Y.inv_mem (Y.pow_mem (x := δ j) (hδ j).1.2.1 l))
    refine (mul_mem_cancel_left (inv_mem (pow_mem (hSubalgebraIdentity_19 j) l))).1 (subalgebraInProof_15 kroneckerMapEqTrace (toSubringInProof_8 i hr b b' (c := c + c) (fun y y' n => ?_) fun l' => ?_))
    · rw [map_mul, castEqMatrix, dg _ _ hy, isAlgClosedIsLocalRing i, ← nu]
      exact mul_mem (dq b b' hy (nu _ ▸ (pow_mem (hSubalgebraIdentity_19 j) l).2) _) (off y y' n)
    · have := (c2.mul (pow_mem z l').1).mul c1
      rwa [smul_mul_assoc, smul_mul_smul_comm, ← pow_add, ← map_mul, ← map_mul, conj_pow, mul_assoc, inv_mul_cancel_right,
        inv_mul_cancel_left, map_pow, nu] at this
  set σ := ρ.J (s.cast o.can.2)
  obtain ⟨_, h⟩ := tr _ (submoduleSpanMono ρ σ)
  obtain ⟨τ, rfl⟩ := (o.inj.2 _).2 ⟨_, (mulLePow_8 _ _ h).1⟩
  have hMat_3 : τ ∈ Δ ⊓ Z := ⟨(hΔ _).2 ⟨h.1, h.2.2.1⟩, (mulLePow_8 _ _ h).2.2.1⟩
  obtain ⟨y, hy, -⟩ := mulIdentity_490 ρ (hk τ) h.2.1
  have n := fun η h => (not_not.1 fun z => n ⟨η, h, z⟩).1
  have := existsThreePosDvdRfl (topSubmodule D M M0 M3Impl tiImpl) (A := ν (δ s ^ N)) (h := ρ.e (σ, 1)) (fun z c => by
    obtain ⟨g, c, e⟩ := ex z c
    have q := commuteGtMul i hr b b' (g := ν (g⁻¹ * δ s ^ N * g)) ((hTor.mul (nu _ ▸ algebraicNumbersToSubalgebra _)).mul rangeNatDegree_23) (fun j => valuationIdentity_60 ρ h hy (t j)) fun l =>
      ⟨_, _, n _ (mul_mem (pow_mem hMat_3 l) (hMat_2 (inv_mem c))), n _ (mul_mem (inv_mem (pow_mem hMat_3 l)) (hMat_2 (inv_mem c))), fun A f => by
        rw [f.trans ((nu _).trans (dg _ _ (finrankEqSubmodule hy l))).symm]
        simp only [← map_mul]
        exact ⟨congrArg ν (by group), congrArg ν (by group)⟩⟩
    have q' := (matrixSingle_2 (hk (g⁻¹ * δ s ^ N * g))).singleIdentity_3 (mulEqOne_7 (hk _)) (ρ.e (σ, 1))
    rw [dg _ (fun j => ((if σ = j.1 then 1 - (j.2.1 : ℤ) else 0 : ℤ) : ℂ)) fun j => (ρ.wt σ j).trans (by split_ifs <;> simp), ← nu] at q'
    have q' := injectiveLieAlgebra D.mem (q'.trans ((congrArg (· * idealEqFinrank (o.mat (g⁻¹ * δ s ^ N * g))⁻¹) q.eq).symm.trans (by
      rw [mul_assoc, nu, mulEqOne_7 (hk _), mul_one]
      exact (dg _ (fun j => ((if σ = j.1 then 1 - (j.2.1 : ℤ) else 0 : ℤ) : ℂ)) fun j => (ρ.wt σ j).trans (by split_ifs <;> simp)).symm)))
    rw [← e]
    conv_rhs => rw [← q']
    rw [mulVec_mulVec, mulVec_mulVec, ← map_mul, ← map_mul, mul_assoc g⁻¹, mul_inv_cancel_left]) (ρ.e (σ, 0))
  rw [mulVecDotProductEq, ρ.wt, mulVec_neg, neg_inj, mulVec_smul, nu, finrankEqSubmodule (hx s)] at this
  exact powNeOne ρ (hδ s).1 (hx s) inlInr_2 zero_ne_one (smul_left_injective ℂ (ρ.e.ne_zero (σ, 0)) (by simpa using this))

end PureShimura.NumberFieldValuationCondition_2.X
