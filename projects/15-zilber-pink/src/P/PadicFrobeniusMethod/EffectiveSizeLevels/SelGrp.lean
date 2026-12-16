import P.PadicFrobeniusMethod.WeightSupportedMatrices.GrpLoc
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.EffectiveSizeLevels.MatrixSubringCondition
import P.PadicFrobeniusMethod.EffectiveSizeLevels.TopMatrixCondition
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius
open Matrix Dt
section
variable {n l : ℕ} {H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData n l} {Λ : ChevalleyGroups.LtImpl l}
end
section
variable {p n : ℕ} (e : Loc p)
variable {e} {g g' : FlipCondition n e.K}
end
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime] {e : padicAlgCl D C p} {P : Pt e}
omit [Fact p.Prime] in
theorem selGrp_9 (grp : MvPolynomialTopCondition_7) (red : MvPolynomialTopCondition_5) (natIdealIdentity : MvPolynomialTopCondition_11) (selGrp : MvPolynomialTopCondition_18) (derivationEqTop : AlgebraicNumbersIsAlgebraicCondition) : MvPolynomialTopCondition_20 := fun D C g selImpl => by
  obtain ⟨c1, -, grp⟩ := grp D C g selImpl
  obtain ⟨c2, -, red⟩ := red D C g selImpl
  obtain ⟨c3Impl, -, natIdealIdentity⟩ := natIdealIdentity D C g selImpl
  obtain ⟨ofNatCond, -, selGrp⟩ := selGrp D C g selImpl
  refine ⟨c1 + c2 + c3Impl + ofNatCond + g.s.N * g.s.N + 2, by omega, fun p _ e eg hc P b γ ⟨_, ⟨h, hW, hu, _, m0⟩, _, hBsInProof, cjImpl, _⟩ => ?_⟩
  have gi := ((grp p e eg (by omega)).1 _ (.inl (.inr rfl))).2
  obtain ⟨r1, r2, addBound⟩ := red p e eg (by omega)
  obtain ⟨n1, n2Impl⟩ := natIdealIdentity p e eg (by omega)
  replace selGrp := selGrp p e eg (by omega) 1
  subst eg
  rw [pow_one, pow_one] at selGrp
  have σ := e.hH.1
  have lieLeNorm : ∀ a ∈ e.subfieldOneMem, a * a⁻¹ = 1 := fun a h => mul_nonsing_inv a ((isUnit_iff_isUnit_det _).1 (gi a h).1)
  have ex : ∀ η ∈ e.subfieldOneMem, KillingFormToSubmoduleCondition (P.existsDetNatAbs η) P → ∃! j, j ∈ ChevalleyGroups.G e.H ⊤ ⊤ ∧ subringInProof_13 (P.existsDetNatAbs η) (P.finrankIdentity j) := fun η a r =>
    let ⟨_, m, _⟩ := (n2Impl _ _ _ m0).2.2.1 η a
    ((n2Impl _ _ _ m).2.2.2.2.1 _ _ _ m0).2 r
  have mu : ∀ {η j η' j'}, mvPolynomialInProof_2 P η j → mvPolynomialInProof_2 P η' j' → mvPolynomialInProof_2 P (η * η') (j * j') := fun a a' => ⟨(gi _ a.1).2.2 _ a'.1,
    mul_mem a.2.1 a'.2.1, mulIdentity_54 (P := P) _ _ ▸ finrankIdentityIdentity_10 (P := P) _ _ ▸
      (n1 _ _ ((n1 _ _ a.2.2).2.2.1 _ a'.1)).2.1 _ (.inl ((n1 _ _ a'.2.2).2.2.2.1 _))⟩
  have un : ∀ {η j j'}, mvPolynomialInProof_2 P η j → mvPolynomialInProof_2 P η j' → j = j' := fun a a' => (ex _ a.1 (a.2.2.1.fieldIdentity P.E)).unique a.2 a'.2
  refine ⟨?_, fun η j s => ⟨fun η' j' s' => ⟨mu s s', fun k => un s (k ▸ s'), fun k => ?_⟩, fun k => ?_⟩,
    fun η a r => (ex η a ((r2 _ _).2 r).1).exists.imp fun _ h => ⟨a, h⟩⟩
  · obtain ⟨_, _, _, _, -, a, -, y', u, u', E, m, l, q⟩ := cjImpl
    exact ⟨hBsInProof.1, y', u, u', E, m, l, ((r2 _ _).2 (((r2 _ _).2 (r1 _ a.2.1).1).2.1 _ (.inr ((r2 _ _).1 q)))).1⟩
  · subst k
    have h1 := (n1 _ _ ((n1 _ _ s.2.2).2.1 _ (.inl (n1 _ _ s'.2.2).1))).2.2.1 _ (gi _ s'.1).2.1
    rw [mulIdentity_54, mulIdentity_54, lieLeNorm _ s'.1, pIdentity_4] at h1
    obtain ⟨-, c, x, a, -⟩ := m0
    have u : IsUnit (h.map e.K.subtype) := hu.map e.K.subtype.mapMatrix
    have m := (gi _ s.1).2.2 _ (gi _ s'.1).2.1
    obtain ⟨c', x', h', a'⟩ := (addBound _ _ _ _ a).1 _ m
    obtain ⟨k, -, k1Impl, k2Impl⟩ := (addBound _ _ _ _ a).2.2.2.2 _ m _ _ _ a'
    have u' : IsUnit h' := isUnit_of_mul_isUnit_left (k2Impl ▸ u)
    obtain ⟨_, -, α, -, -, e1, e2⟩ := (n1 _ _ h1).2.2.2.2 _ _ _ _ _ _ a' a u' (by
      rwa [k2Impl, ← Matrix.mul_assoc, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 u'), Matrix.one_mul])
    rw [a.cardEqLinearMap (derivationEqTop D _ selImpl e.factorialBound).1 u e2, matrixIdentity_22, Matrix.one_mul, show (P.existsDetNatAbs _).a = P.a * _ from rfl, ‹P.a = 1›,
      Matrix.one_mul] at e1
    rw [← Matrix.one_mul η', e1, Matrix.mul_assoc, mul_eq_one_comm.1 (lieLeNorm _ s'.1), Matrix.mul_one]
  · have hγ := kMembership_2 (e := e) hBsInProof
    obtain ⟨h', m, k₁, b₁, rfl⟩ := (n2Impl _ _ _ m0).2.2.1 η s.1
    obtain ⟨e1, k₂, b₂, e2⟩ := ((n2Impl _ _ _ m).2.2.2.2.1 _ _ _ ((n2Impl _ _ _ m0).2.2.2.1 j s.2.1)).1 s.2.2
    have jW : j ∈ ChevalleyGroups.G e.H ⊤ e.W.toSubring := by
      rw [← Matrix.mul_one j, ← (emptyMembership σ hW).2.1, ← Matrix.mul_assoc, e2]
      exact mul_mem (mul_mem (mul_mem hW b₁) b₂) (emptyMembership σ hW).1
    have hGt_17 : j.map e.σ = j := by
      have h1 := ((((selGrp _).2 _ (((selGrp P).2 _ cjImpl).2.1 η s.1)).1 _ _ (((selGrp P).2 _ cjImpl).2.2.1 j)).2.2 s.2.2)
      have h2 := (n1 _ _ h1).2.2.1 _ (gi _ hγ).2.1
      rw [mulIdentity_54, mulIdentity_54, ← Matrix.mul_assoc, ← k, Matrix.mul_assoc, lieLeNorm _ hγ, Matrix.mul_one,
        show ((P.existsDetNatAbs γ).finrankIdentity _).existsDetNatAbs γ⁻¹ = ((P.existsDetNatAbs γ).existsDetNatAbs γ⁻¹).finrankIdentity _ from rfl, mulIdentity_54, lieLeNorm _ hγ, pIdentity_4] at h2
      exact un ⟨s.1, subalgebraMembership two_ne_zero.isUnit e.σ.toRingHom (fun _ _ => Subring.mem_top _) s.2.1, h2⟩ s
    have finrankEqSubmodule : ∀ m : ℕ, mvPolynomialInProof_2 P (η ^ (m + 1)) (j ^ (m + 1)) := fun m => by
      induction m with
      | zero => rwa [zero_add, pow_one, pow_one]
      | succ m ih => rw [pow_succ, pow_succ j]; exact mu ih s
    have I : ∀ g ∈ ChevalleyGroups.G e.H ⊤ e.W.toSubring, e.I g := fun g h => ChevalleyGroups.aMembership_3 (e.starIdentity (by omega)) h
    obtain ⟨f, hf⟩ := e.idealInclusion e.s.N
    obtain ⟨i, i', ne, hi⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (p ^ (e.s.N * e.s.N) + 1) => f (j ^ i.1)) (by simp)
    wlog lt : i'.1 < i.1 generalizing i i'
    · exact this i' i ne.symm hi.symm (by have := Fin.val_ne_of_ne ne; omega)
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt lt
    have hPowEqMapPow_2 : ∀ m : ℕ, (j ^ m).map e.σ = j ^ m := fun m => (map_pow e.σ.mapMatrix j m).trans (congrArg (· ^ m) hGt_17)
    have h3 := Loc.S.mul (I _ (emptyMembership σ (pow_mem jW i'.1)).1) (hf _ _ ((I j jW).pow _) ((I j jW).pow _) (hPowEqMapPow_2 _) (hPowEqMapPow_2 _) hi)
    rw [hm, add_assoc, pow_add, Matrix.mul_sub, ← Matrix.mul_assoc, (emptyMembership σ (pow_mem jW i'.1)).2.2, Matrix.one_mul] at h3
    refine ⟨jW, hGt_17, ?_, m + 1, m.succ_pos, le_trans (show m + 1 ≤ p ^ (e.s.N * e.s.N) by have := i.2; omega) (Nat.pow_le_pow_right (by omega)
      ((Nat.le_add_left _ _).trans (Nat.le_add_right _ 2))), finrankEqSubmodule m, Commute.pow_left k _, fun a a' => ?_⟩
    · rw [hGt_17] at e1
      exact ((congrArg (· * j) e1).trans (by rw [Matrix.mul_assoc, (emptyMembership σ jW).2.2, Matrix.mul_one])).symm
    · rw [← pow_sub_one_mul a.pos.ne']
      exact Loc.S.mul (h3.i.pow _) h3 a a'
end PureShimura.PadicFrobenius
