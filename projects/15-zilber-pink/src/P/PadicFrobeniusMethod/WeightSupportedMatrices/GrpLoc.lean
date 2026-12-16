import P.PadicFrobeniusMethod.WeightSupportedMatrices.Nonnegative
import P.PadicFrobeniusMethod.WeightSupportedMatrices.StdSubmonoid

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius
open Matrix Dt
section
variable {n l : ℕ} {H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData n l} {Λ : ChevalleyGroups.LtImpl l}
theorem intermediateFieldIff (σ : ChevalleyGroups.Std H) (F : Type) [Field F] [CharZero F] : ChevalleyGroups.TwoFamGenSymData H F :=
  σ.valuationLtOne le_rfl (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit
theorem emptyMembership (σ : ChevalleyGroups.Std H) {F : Type} [Field F] [CharZero F] {A : Subring F} {g : FlipCondition n F} (h : g ∈ ChevalleyGroups.G H Λ A) :
    g⁻¹ ∈ ChevalleyGroups.G H Λ A ∧ g * g⁻¹ = 1 ∧ g⁻¹ * g = 1 := by
  obtain ⟨g', a, b, c⟩ := (intermediateFieldIff σ F).mulEqOne h
  rw [inv_eq_right_inv b]
  exact ⟨a, b, c⟩
theorem subalgebraMembership {R R' : Type} [CommRing R] [CommRing R'] (h2 : IsUnit (2 : R)) (φ : R →+* R') {A : Subring R} {A' : Subring R'}
    (hA : ∀ a ∈ A, φ a ∈ A') {g : FlipCondition n R} (h : g ∈ ChevalleyGroups.G H Λ A) : g.map φ ∈ ChevalleyGroups.G H Λ A' :=
  (sup_le (ChevalleyGroups.maxBound fun ν u a b => Submonoid.mem_comap.2 ((ChevalleyGroups.mapMatrixEqUnits φ ν u).symm ▸ ChevalleyGroups.gMembership (ChevalleyGroups.submonoidSubsetClosureMem ν (hA _ a) (hA _ b))))
    (ChevalleyGroups.monotoneLe fun i a b x c => Submonoid.mem_comap.2 ((ChevalleyGroups.mapMatrixIdentity_3 φ h2 i x).symm ▸ ChevalleyGroups.leSupRightMvPolynomialMem a b (hA _ c))) :
      ChevalleyGroups.G H Λ A ≤ (ChevalleyGroups.G H Λ A').comap φ.mapMatrix) h
end
section
variable {p n : ℕ} (e : Loc p)
def Loc.I (g : FlipCondition n e.K) : Prop := ∀ i j, g i j ∈ e.W
def Loc.S (g : FlipCondition n e.K) : Prop := ∀ i j, e.v.ν (g i j).1 < 1
variable {e} {g g' : FlipCondition n e.K}
theorem Loc.I.mul (h : e.I g) (h' : e.I g') : e.I (g * g') := fun i j => sum_mem fun k _ => mul_mem (h i k) (h' k j)
theorem Loc.I.pow (h : e.I g) (k : ℕ) : e.I (g ^ k) := by
  induction k with
  | zero => exact fun i j => by rw [pow_zero, Matrix.one_apply]; split_ifs; exacts [one_mem _, zero_mem _]
  | succ k ih => exact pow_succ g k ▸ ih.mul h
theorem Loc.S.i (h : e.S g) : e.I g := fun i j => (e.valuationLePow_2 _).2 (h i j).le
theorem Loc.S.mul (h : e.I g) (h' : e.S g') : e.S (g * g') := fun i j => e.valuationStrictBound_2.1 (by
  rw [Matrix.mul_apply, AddSubmonoidClass.coe_finset_sum]
  refine Valuation.map_sum_lt _ one_ne_zero fun k _ => e.valuationStrictBound_2.2 ?_
  rw [Subfield.coe_mul, map_mul]
  exact (mul_le_of_le_one_left (e.v.ν.nonneg _) ((e.valuationLePow_2 _).1 (h i k))).trans_lt (h' k j))
theorem Loc.isUnitIffEval (e : Loc p) {m : ℕ} (h : m.Coprime p) : e.v.ν m = 1 := by
  obtain ⟨_, j, hj⟩ := e.cp
  rw [hj, map_natCast, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_natCast_eq_one_iff.2 h.symm]
theorem Loc.starIdentity (e : Loc p) (h : 2 < p) : IsUnit (2 : e.W.toSubring) := by
  have : e.v.ν 2 = 1 := by exact_mod_cast e.isUnitIffEval ((Nat.coprime_primes Nat.prime_two e.v.hp.1).2 h.ne)
  exact IsUnit.of_mul_eq_one ⟨2⁻¹, (e.valuationLePow_2 _).2 (show e.v.ν 2⁻¹ ≤ 1 by rw [map_inv₀, this, inv_one])⟩
    (Subtype.ext (mul_inv_cancel₀ two_ne_zero))
theorem Loc.idealInclusion (e : Loc p) (n : ℕ) : ∃ f : FlipCondition n e.K → Fin n × Fin n → Fin p, ∀ g g', e.I g → e.I g' → g.map e.σ = g →
    g'.map e.σ = g' → f g = f g' → e.S (g - g') := by
  haveI := Fact.mk e.v.hp.1
  have : ∀ a : e.K, ∃ r : Fin p, a ∈ e.W → e.σ a = a → e.w.V.valuation (a - (r : ℕ)) < 1 := fun a => by
    by_cases h : a ∈ e.W ∧ e.σ a = a
    · let π := IsLocalRing.residue e.w.V
      have z : ∀ x, π x = 0 ↔ e.w.V.valuation x < 1 := fun x =>
        (IsLocalRing.residue_eq_zero_iff x).trans (e.w.V.valuation_lt_one_iff x)
      haveI : CharP (IsLocalRing.ResidueField e.w.V) p := (CharP.charP_iff_prime_eq_zero e.v.hp.1).2
        ((map_natCast π p).symm.trans ((z p).2 e.w.lt))
      have h1 : π ⟨a, h.1⟩ ^ p = π ⟨a, h.1⟩ := by
        rw [← map_pow, eq_comm, ← sub_eq_zero, ← map_sub, z]
        have := (e.v.fr a).2 ((e.valuationLePow_2 _).1 h.1)
        rw [← e.hK.1, h.2] at this
        exact e.valuationStrictBound_2.2 this
      obtain ⟨r, hr⟩ : π ⟨a, h.1⟩ ∈ (ZMod.castHom dvd_rfl (IsLocalRing.ResidueField e.w.V)).fieldRange :=
        (bot_le : (⊥ : Subfield _) ≤ _) ((Subfield.mem_bot_iff_pow_eq_self _ p).2 h1)
      refine ⟨⟨r.val, r.val_lt⟩, fun _ _ => (z (⟨a, h.1⟩ - r.val)).1 ?_⟩
      rw [map_sub, map_natCast, ← hr, ZMod.castHom_apply, ZMod.natCast_val, sub_self]
    · exact ⟨⟨0, e.v.hp.1.pos⟩, fun a b => (h ⟨a, b⟩).elim⟩
  choose r hr using this
  refine ⟨fun g i => r (g i.1 i.2), fun g g' a a' b b' c i j => e.valuationStrictBound_2.1 ?_⟩
  have h1 := hr _ (a i j) (congrFun (congrFun b i) j)
  rw [show r (g i j) = r (g' i j) from congrFun c (i, j)] at h1
  simpa using Valuation.map_sub_lt _ h1 (hr _ (a' i j) (congrFun (congrFun b' i) j))
end
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime] {e : padicAlgCl D C p} {P : Pt e}
theorem mulIdentity_54 (η η') : (P.existsDetNatAbs η).existsDetNatAbs η' = P.existsDetNatAbs (η * η') := congrArg (Pt.mk P.y · P.E) (Matrix.mul_assoc _ _ _)
theorem pIdentity_4 : P.existsDetNatAbs 1 = P := congrArg (Pt.mk P.y · P.E) (Matrix.mul_one _)
theorem finrankIdentityIdentity_10 (g g') : (P.finrankIdentity g').finrankIdentity g = P.finrankIdentity (g * g') := congrArg (Pt.mk P.y P.a) (by
  rw [Matrix.map_mul, Matrix.mul_assoc]; rfl)
theorem finrankIdentityEqP : P.finrankIdentity 1 = P := congrArg (Pt.mk P.y P.a) (by rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul])
theorem RelativeInequalityAt.cardEqLinearMap (notBallCountable : E.SubfieldExplicitInequalities D) {c x h} (a : RelativeInequalityAt P c x h) (u : IsUnit h) {α : FlipCondition D.n ℚ} (k : P.E * matrixInProof_3.idealEqFinrank α = P.E) : α = 1 := by
  obtain ⟨-, -, Q, ⟨d, -, β, ⟨-, -, β', -, e1, -⟩, -, -, e3Impl⟩, -, E₀, on, e4⟩ := a
  have h1 : E₀ * matrixInProof_3.idealEqFinrank (β * α - β) = 0 := by
    rw [← Matrix.one_mul E₀, ← nonsing_inv_mul h ((isUnit_iff_isUnit_det _).1 u), Matrix.mul_assoc _ h, ← e4, Matrix.mul_assoc,
      show matrixInProof_3.idealEqFinrank (β * α - β) = matrixInProof_3.idealEqFinrank (β * α) - matrixInProof_3.idealEqFinrank β from map_sub (Rat.castHom ℂ).mapMatrix _ _, castEqMatrix, Matrix.mul_sub,
      ← Matrix.mul_assoc Q.E, e3Impl, k, sub_self, Matrix.mul_zero]
  have h2 : β * α - β = 0 := Matrix.ext fun i j => congrFun (notBallCountable (fun i => (β * α - β) i j) fun y hy => funext fun k => by
    have := congrFun (((c.fr _ _ _ on).2.1.2.2.1 fun i => matrixInProof_3.idealEqFinrank (β * α - β) i j).1 (funext fun i => congrFun (congrFun h1 i) j) y hy) k
    refine Complex.ofReal_injective (Eq.trans ?_ this)
    simp [ofRealIdentity_2, ad, comapIdentity, isAdicCompleteIdeal, mulVec, dotProduct, Matrix.sum_apply]) i
  rw [← Matrix.one_mul α, ← e1, Matrix.mul_assoc, sub_eq_zero.1 h2]

omit [Fact p.Prime] in
theorem totalDegreeEqAeval (grp : AddSubgroupMatrixCondition) (red : SubmoduleIsHomogeneousCondition) (natIdealIdentity : SubringFinrankIdentityCondition) (selGrp : RelativeInequalityAtSubringCondition) (derivationEqTop : AlgebraicNumbersIsAlgebraicCondition) : MvPolynomialAnalyticOnNhdCondition := fun D C g selImpl => by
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
