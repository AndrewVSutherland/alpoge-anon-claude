import P.IntegralShimuraModels.IntegralAffineCharts.CompAevalEqEtale
import P.IntegralShimuraModels.IntegralAffineCharts.InclusionLeSupLeft

set_option autoImplicit false
noncomputable section
namespace PureShimura.IntegralAffineCharts.B2Impl
open Matrix PureShimura.matrixInProof_3 DetIdentityAlgAlgebraicNumbersToData IsLocalRing
open IntegralLieConnections (ClosureIsPreconnectedCondition)
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {s : DepTauCardDepData} {K : dualNumber} {W : DetIdentityAlgAlgebraicNumbersToData D C s K} {l N p M : ℕ} {H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData s.N l} {v : valuationSubringInProof p}
  {y y' : MatrixMvPolynomialCondition D.n ℝ} {a b : W.F}
theorem isLocalRingIffValuation_2 {z z' : v.V} : residue v.V z = residue v.V z' ↔ v.V.valuation (z - z' : ℂ) < 1 := by
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, v.V.valuation_lt_one_iff]; rfl
theorem residueEqZero_3 : residue v.V p = 0 := (residue_eq_zero_iff _).2 ((v.V.valuation_lt_one_iff _).2 v.lt)
variable (W v) in
def subringInProof_13 (m : y ∈ D.X) (m' : y' ∈ D.X) : Subring W.F where
  carrier := {a | ∃ z z' : v.V, W.subringInProof_10 y a z ∧ W.subringInProof_10 y' a z' ∧ residue v.V z = residue v.V z'}
  one_mem' := ⟨1, 1, vMemLinearMap m, vMemLinearMap m', rfl⟩
  zero_mem' := ⟨0, 0, depEqConstantCoeff m, depEqConstantCoeff m', rfl⟩
  neg_mem' := fun ⟨z, z', a, b, c⟩ => ⟨-z, -z', a.existsCharZeroIsAlgClosed, b.existsCharZeroIsAlgClosed, by rw [map_neg, map_neg, c]⟩
  mul_mem' := fun ⟨z, z', a, b, c⟩ ⟨w, w', a', b', c'⟩ => ⟨z * w, z' * w', a.mul a', b.mul b', by rw [map_mul, map_mul, c, c']⟩
  add_mem' := fun ⟨z, z', a, b, c⟩ ⟨w, w', a', b', c'⟩ => ⟨z + w, z' + w', a.add a', b.add b', by rw [map_add, map_add, c, c']⟩
theorem mulEqOne_34 {F : Type} [Field F] {U : Subring F} {x : F} (i : IsIntegral U x) (m : x⁻¹ ∈ U) : x ∈ U := by
  rcases eq_or_ne x 0 with rfl | x0
  · exact zero_mem _
  obtain ⟨f, finsuppAntidiagIffDegree, z⟩ := i
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, finsuppAntidiagIffDegree.coeff_natDegree, map_one, one_mul, add_eq_zero_iff_neg_eq] at z
  refine (congrArg (· ∈ U) (mul_right_cancel₀ (pow_ne_zero f.natDegree x0) ?_)).mpr (neg_mem (sum_mem (t := Finset.range f.natDegree)
    fun i _ => mul_mem (f.coeff i).2 (pow_mem m (f.natDegree - (i + 1)))))
  rw [neg_mul, Finset.sum_mul]
  refine (congrArg (x * ·) z.symm).trans ?_
  beta_reduce
  rw [mul_neg, Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun i a => ?_)
  rw [inv_pow, pow_sub₀ _ x0 (Finset.mem_range.1 a), mul_inv, inv_inv, mul_assoc, mul_right_comm, inv_mul_cancel₀ (pow_ne_zero _ x0),
    one_mul, pow_succ', mul_left_comm]
  rfl
variable (A : W.FinFiniteDimensionalAlgebraicData H N) {m : y ∈ D.X} {m' : y' ∈ D.X}
include A
theorem subringMembership_11 (h : a ∈ subringInProof_13 W v m m') (n : a ≠ 0) (i : a⁻¹ ∈ W.subringInProof_34 y v.V.toSubring) : a⁻¹ ∈ subringInProof_13 W v m m' := by
  obtain ⟨z, z', e, e', c⟩ := h
  obtain ⟨w, u, f⟩ := (subringIff_4 m).1 i
  have o : z * ⟨w, u⟩ = 1 := Subtype.ext ((e.mul f).toPIdentity ((mul_inv_cancel₀ n).symm ▸ vMemLinearMap m))
  have r := (residue_ne_zero_iff_isUnit z).2 (.of_mul_eq_one _ o)
  obtain ⟨w', o'⟩ := ((residue_ne_zero_iff_isUnit z').1 (c ▸ r)).exists_right_inv
  have o₁ : (z' : ℂ) * w' = 1 := congrArg Subtype.val o'
  exact ⟨⟨w, u⟩, w', f, eq_inv_of_mul_eq_one_right o₁ ▸ A.fderivIdentity e' (left_ne_zero_of_mul_eq_one o₁),
    mul_left_cancel₀ r (by rw [← map_mul, o, c, ← map_mul, o'])⟩
theorem toSubringLeSubring_2 : coeffEqSupport W.F v.V.toSubring ≤ subringInProof_13 W v m m' := powLeAdd_2 fun c u => ⟨⟨_, u⟩, ⟨_, u⟩, A.algebraMapMemSubring m c, A.algebraMapMemSubring m' c, rfl⟩
theorem sLeSubring_4 (V : W.PrimeSubgroupEquivEtaleLamToData N v) {j S} (L : W.subringInProof_54 v.V M j S) {ε : S →+* v.V} (t : W.Pt y (comapIffValuation_3 v ε)) (h : submoduleAddSubmonoid v C M 0 y y') :
    S ≤ subringInProof_13 W v m m' := by
  obtain ⟨i, c, c', q⟩ := h
  obtain ⟨lv, sl, h, h1, h0, h2, h3⟩ := L.idealMembership_2
  have c₀ := A.subMemSubmodule (ε := ε.comp (Subring.inclusion L.le)) (t.finrankBound L.le)
  have existsEqNegOfNatSmul := ((A.reg y m i).1 c.2.1).1
  have k : W.B v.V.toSubring M i ≤ subringInProof_13 W v m m' := fun b u => by
    obtain ⟨g, g1, g2⟩ := V.evalGt_4 M i lv b u
    refine ⟨⟨_, g1.1 y c⟩, ⟨_, g1.1 y' c'⟩, g2 y m c.2.1, g2 y' m' c'.2.1, isLocalRingIffValuation_2.2 (q g (by simpa using g1) fun γ w x n z => ?_)⟩
    have e := A.subringArithmeticAction_2 w.1 u.1 (g2 x n z)
    have f := (((A.val 1 _ (subMembershipAddIff w.1) i i).2 x n).2 z).1
    rw [A.oneMulSubringEq_2 (subMembershipLePow lv.2 w.1), div_self existsEqNegOfNatSmul, arithmeticActionMulIdentity] at f
    exact (g2 _ e.1 fun o => by simpa [o] using f.toPIdentity (vMemLinearMap n)).toPIdentity e
  have fb := A.leInfSBoundLe lv.2 (leSupRightSubsetClosureMem (O := v.V.toSubring) (i := i) (W.i j))
  have pairIdentity : W.f i (W.i j) ≠ 0 := div_ne_zero (A.valueNeZero_12 j) existsEqNegOfNatSmul
  have k₀ : W.B v.V.toSubring M (W.i j) ≤ subringInProof_13 W v m m' := fun b u => subringBound fb pairIdentity k (subringMembership_11 A (k fb) pairIdentity ((subringIff_4 m).2
    ⟨_, c₀.2.2.1 i, (congrArg (W.subringInProof_10 y · _) (inv_div (W.ζ 1 (W.i j)) (W.ζ 1 i))).mpr (A.subringInProof_66 m c₀.2.1 i)⟩)) ((differentiableAtEqToP u.2 i).imp fun n w => ⟨mul_mem (pow_mem fb.1 n) u.1, w⟩)
  have hb : h ∈ W.B v.V.toSubring M (W.i j) := ⟨h1, (h3 1 (one_mem _)).elim fun n w => .of_pow n.succ_pos (mul_one (h ^ (n + 1)) ▸ w :)⟩
  have polynomialMvPolynomial_3 : subringInProof_13 W v m m' ≤ W.subringInProof_34 y v.V.toSubring := fun _ ⟨z, _, e, _⟩ => (subringIff_4 m).2 ⟨_, z.2, e⟩
  exact fun b u => subringBound hb h0 k₀ (subringMembership_11 A (k₀ hb) h0 (mulEqOne_34 (isIntegralInProof_6 (sup_le (fun x w => (subringIff_4 m).2 ⟨_, (ε ⟨x, w⟩).2, t ⟨x, w⟩⟩)
    ((toSubringLeSubring_2 A).trans polynomialMvPolynomial_3)) h2) ((inv_inv h).symm ▸ polynomialMvPolynomial_3 (k₀ hb)))) ((h3 b u).elim fun n w => ⟨_, mul_mem (pow_mem h1 _) (sl u), w⟩)
theorem supLeFull (V : W.PrimeSubgroupEquivEtaleLamToData N v) {j S} (L : W.subringInProof_54 v.V M j S) (c : M.Coprime p) (h : S ≤ subringInProof_13 W v m m') : submoduleAddSubmonoid v C M 0 y y' := by
  have k := sup_le (L.le.trans h) (L.full.trans (sup_le h (toSubringLeSubring_2 A)))
  choose z z' e e' q using k
  obtain ⟨ε, t⟩ := existsOneMemInclusion v fun x w => ⟨_, (z w).2, e w⟩
  obtain ⟨ε', t'⟩ := existsOneMemInclusion v fun x w => ⟨_, (z' w).2, e' w⟩
  refine ⟨_, A.subMemSubmodule (ε := ε.comp (Subring.inclusion le_sup_left)) (t.finrankBound _), A.subMemSubmodule (ε := ε'.comp (Subring.inclusion le_sup_left)) (t'.finrankBound _),
    fun f u _ => ?_⟩
  obtain ⟨n, a, b, w⟩ := V.evalGt_3 M j f L.idealMembership_2.1 c (by simpa using u)
  have := isLocalRingIffValuation_2.1 (show residue v.V (∑ i, a i * ε (b i)) = residue v.V (∑ i, a i * ε' (b i)) by
    simp only [map_sum, map_mul, fun x => show ε x = z x.2 from Subtype.ext ((t x).toPIdentity (e x.2)),
      fun x => show ε' x = z' x.2 from Subtype.ext ((t' x).toPIdentity (e' x.2)), q])
  rw [w y _ t, w y' _ t']
  simpa using this
omit A

theorem isAdicCompleteInProof (de : SubmoduleAnalyticOnNhdCondition) (ez : IsNoetherianRingFiniteTypeCondition) (cl : AddSubmonoidProjCondition) (he : EtaleValuationSubringCondition) (pt : SubmoduleCondition_6) (co : ClosureIsPreconnectedCondition) : EtaleCoordinatesToRingHomCondition := by
  intro D C s K W l H N A p _ v V M R _ δ R' _ ι c
  obtain ⟨-, _, -, etaleLam, ex, derivationRatFunc_2, un⟩ := (cl p _ _ _ Fact.out δ.grImpl).2 _ ι c
  obtain ⟨d, a₀, b⟩ := algebraMapIdentity δ de co A
  choose d' hd using fun i => derivationRatFunc_2 (d i)
  have dt : ∀ i j, d' i (ι (δ.φ ((W.P δ.j).t j))) = if i = j then 1 else 0 := fun i j =>
    (hd i _).trans ((congrArg ι (b.du.1 i j)).trans (by simp [apply_ite ι]))
  have cn := fun i => (b.cn ι (d' i) (ι ∘ a₀ i)).2 (by simp only [dt]; simp)
  obtain ⟨-, k1Impl, k2Impl⟩ := co s _ _ _ _ (A.etaleLam δ.j).2.1 (subfieldInProof_18 (ι.comp δ.φ) (A.etaleLam δ.j).2.2.1) _ (mapMatrixMulIdentity ι δ.iso.1)
  have p3Impl := fun ε => (pt D C s K W l H N A δ.j).2.2 v.V M δ.S ε δ.mulMemToSubmodule
  have hs := c.2.1.toIsHausdorff
  refine ⟨⟨R', c.2.1, c.1, _, etaleLam, d', dt, _, fun i j => congrFun (k1Impl _ _ _ _ (cn i) (cn j) fun r => sub_eq_zero.1 (DFunLike.congr_fun
      (un R' (((d' i).toLinearMap ∘ₗ (d' j).toLinearMap - (d' j).toLinearMap ∘ₗ (d' i).toLinearMap).toAddMonoidHom) hs fun r => by
        simp [hd, b.du.2 i j]) r)), k2Impl d' _ cn
      ((congrArg (fun m : FlipCondition s.m R' => IsUnit m.det) (Matrix.ext dt : (of fun i j => d' i (ι (δ.φ ((W.P δ.j).t j)))) = 1)).mpr (by simp)),
    fun x y E => δ.PointOfChartSpecialization (x.comp ι) y ∧ E = δ.g.map (comapIffValuation_3 v (x.comp ι)) * W.E δ.j y, fun x x' y E ⟨t, _⟩ e => ?_, ?_, ?_⟩,
    .refl _, c, fun i => ⟨rfl, cn i⟩, fun _ _ _ => Iff.rfl⟩
  · haveI := (comapIffValuation_3 v x).charZero
    haveI : CharZero W.F := algebraRat.charZero _
    refine ((p3Impl _).1 fun r z u => (congrArg Subtype.val (e _ fun i => aevalEqZero_6 _ ?_)).trans ((t r).toPIdentity (u ▸ A.algebraMapMemSubring t.zModIff z))).imp
      fun y' t' => ⟨_, t', rfl⟩
    exact ((isAlgebraic_algHom_iff δ.S.subtype.toIntAlgHom δ.S.subtype_injective).1 (u ▸ (((IsFractionRing.isAlgebraic_iff ℤ ℚ _).2
      (Algebra.IsAlgebraic.isAlgebraic z)).algHom (algebraMap AlgebraicNumbersImpl W.F).toIntAlgHom) :)).algHom (ι.comp δ.lam).toIntAlgHom
  · rintro x y _ ⟨t, rfl⟩
    obtain ⟨-, f1, f2⟩ := A.fr δ.j y ((comapIffValuation_3 v (x.comp ι)).comp δ.φ) fun r => t ⟨r, δ.mulMemToSubmodule.le r.2⟩
    refine ⟨⟨_, A.subMemSubmodule (ε := (x.comp ι).comp δ.φ) (t.finrankBound δ.mulMemToSubmodule.le)⟩, (f1 _ (existsSubsemiringDepUnits (comapIffValuation_3 v (x.comp ι)) δ.iso)).1, fun y' E' => ⟨fun ⟨t', e⟩ =>
      (((p3Impl _).2 y y' t).1 t').imp fun γ u => ⟨u.1, u.2, by rw [e, u.2, Matrix.mul_assoc, f2 γ (subMembershipLePow δ.mulMemToSubmodule.idealMembership_2.1.2 u.1)]⟩,
      fun ⟨γ, u, e, e'⟩ => ⟨((p3Impl _).2 y y' t).2 ⟨γ, u, e⟩, ?_⟩⟩⟩
    rw [← f2 γ (subMembershipLePow δ.mulMemToSubmodule.idealMembership_2.1.2 u), ← e, ← Matrix.mul_assoc] at e'
    have := congrArg (· * γ⁻¹.1.map (Int.cast : ℤ → ℂ)) e'
    simpa only [Matrix.mul_assoc, show γ.1.map (Int.cast : ℤ → ℂ) * γ⁻¹.1.map Int.cast = 1 from (L.idealIdentityIdentity γ).1, Matrix.mul_one]
      using this
  · rintro x y _ ⟨t, -⟩ y'
    refine ⟨fun h => ?_, fun ⟨x', ⟨⟨_, t', _⟩, q⟩, _⟩ => supLeFull A (m := t.zModIff) (m' := t'.zModIff) V δ.mulMemToSubmodule δ.isRelPrimeBind fun r u =>
      ⟨_, _, t ⟨r, u⟩, t' ⟨r, u⟩, isLocalRingIffValuation_2.2 (q _)⟩⟩
    choose z z' e e' q using sLeSubring_4 A (m := t.zModIff) (m' := h.choose_spec.2.1.1) V δ.mulMemToSubmodule (ε := (x.comp ι).comp δ.lam) t h
    obtain ⟨ε, t'⟩ := existsOneMemInclusion v fun x w => ⟨_, (z' w).2, e' w⟩
    obtain ⟨x₀, ⟨rfl, r⟩, u⟩ := (he _ _ _ (CardSubMembershipCondition.etaleLam ez A δ).2.1).1 v.V ε ((residue v.V).comp (x.comp ι)) (RingHom.ext fun r =>
      (congrArg _ (Subtype.ext ((t r).toPIdentity (e r.2)))).trans ((q r.2).trans (congrArg _ (Subtype.ext ((e' r.2).toPIdentity (t' r))))))
    obtain ⟨x', rfl, u'⟩ := ex _ x₀ V.pr.2.2.1
    refine ⟨x', ⟨⟨_, t', rfl⟩, fun f => isLocalRingIffValuation_2.1 ?_⟩, fun x'' ⟨⟨_, t'', _⟩, q⟩ => u' _ (u _ ⟨RingHom.ext fun r =>
      Subtype.ext ((t'' r).toPIdentity (t' r)), RingHom.ext fun r => (isLocalRingIffValuation_2.2 (q _)).symm⟩)⟩
    obtain ⟨f₀, w, o⟩ := c.2.2.1 f
    rw [eq_add_of_sub_eq o]
    simp only [map_add, map_mul, map_natCast x, map_natCast x', residueEqZero_3, zero_mul]
    exact congrArg _ (DFunLike.congr_fun r f₀).symm

end PureShimura.IntegralAffineCharts.B2Impl
