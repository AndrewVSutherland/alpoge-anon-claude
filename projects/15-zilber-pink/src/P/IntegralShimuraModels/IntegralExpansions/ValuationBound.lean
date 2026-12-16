import P.IntegralShimuraModels.IntegralExpansions.AddBound

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.IntegralExpansions.P
open PureShimura.GradedRingModels IsLocalRing Finset
open PureShimura.GradedRingModels.subgroupInProof hiding X ext

section
variable {Ω : Type} [Field Ω] {K L : Subfield Ω} {w w' : ValuationSubring Ω} {N f f' p : ℕ} {x y : Ω}
theorem addLeN_8 (d : TotalDegreeTopCondition K L N) (e : ∀ a ∈ K, a ∈ w ↔ a ∈ w') (n : ¬ ∀ y ∈ L, y ∈ w ↔ y ∈ w') {x : Fin f → Ω} {x' : Fin f' → Ω}
    (h : AlgebraicIndependentIntermediate K L w x) (h' : AlgebraicIndependentIntermediate K L w' x') : f + f' ≤ N := by
  simpa using singleMembership Ω K L N d 2 ![w, w'] ![f, f'] (Fin.cons x (Fin.cons x' finZeroElim))
    (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun _ _ => id, fun a b => (e a b).1⟩,
      Fin.forall_fin_two.2 ⟨fun a b => (e a b).2, fun _ _ => id⟩⟩)
    (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun _ => rfl, fun a => absurd a n⟩,
      Fin.forall_fin_two.2 ⟨fun a => absurd (fun y b => (a y b).symm) n, fun _ => rfl⟩⟩) (Fin.forall_fin_two.2 ⟨h, h'⟩)
theorem powGt_91 (hp : p.Prime) (h : w.valuation p < 1) (hx : x ∈ L) (hw : x ∈ w) (a : ∃ a ∈ K, w.valuation (x ^ p - a) < 1)
    (b : ∀ b ∈ K, 1 ≤ w.valuation (x - b)) : AlgebraicIndependentIntermediate K L w fun i : Fin p => x ^ i.1 := by
  obtain ⟨a, a1, a2⟩ := a
  refine ⟨fun i => ⟨pow_mem hx _, pow_mem hw _⟩, fun c c1 c2 i => ?_⟩
  simpa using valuationLtOne_2 hp h hw a1 a2 b (c := fun i => if h : i < p then c ⟨i, h⟩ else 0)
    (fun i => by by_cases e : i < p <;> simp [e, c1]) (by simpa [smImpl, sum_range] using c2) i i.2
theorem algebraicIndependentElim_2 (hy : y ∈ L) (hw : y ∈ w) (b : ∀ a ∈ K, 1 ≤ w.valuation (y - a)) : AlgebraicIndependentIntermediate K L w ![1, y] := by
  refine ⟨Fin.forall_fin_two.2 ⟨⟨one_mem _, one_mem _⟩, hy, hw⟩, fun c c1 c2 => ?_⟩
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at c2
  have k := valuationLtOne_10 (c1 1).2 fun u => (b _ (div_mem (neg_mem (c1 0).1) (c1 1).1)).not_gt (lt_of_eq_of_lt (congrArg _ (by
    have := (valuationIffCoeff.1 u).1
    field_simp
    ring)) (small c2 (valuationIffCoeff.1 u).2.2))
  exact Fin.forall_fin_two.2 ⟨by simpa using w.valuation.map_sub_lt c2 (small k hw), k⟩
end

variable {T : subgroupInProof} {m m' : T.AlgebraicNumbersMatrixIntermediate} {V : ValuationSubring ℂ} {p : ℕ} {w w' : ValuationSubring T.Ω} {κ : Type} [Field κ]
  {r : m.A V ⊤ →+* κ}
theorem detIdentity_2 (R : mvPowerSeries r) {L : Type} [Field L] (χ : m.A V ⊤ →+* L) (h : ∀ a, χ a = 0 ↔ a ∈ m.aevalIdentity_2 V ⊤) :
    ∃ e : κ →+* L, ∀ a, e (r a) = χ a := by
  choose a a' z q using mvPolynomialEqEval R
  have n : ∀ {a}, r a ≠ 0 → χ a ≠ 0 := fun z e => z ((R.1 _).2 ((h _).1 e))
  have k : ∀ y b b', r b' ≠ 0 → y * r b' = r b → χ (a y) / χ (a' y) = χ b / χ b' := fun y b b' z' e => by
    rw [div_eq_div_iff (n (z y)) (n z'), ← sub_eq_zero, ← map_mul, ← map_mul, ← map_sub, h, ← R.1, map_sub, map_mul, map_mul, ← q, ← e]
    ring
  have k1Impl : ∀ b, χ (a (r b)) / χ (a' (r b)) = χ b := fun b => (k _ b 1 (by simp) (by simp)).trans (by simp)
  refine ⟨⟨⟨⟨fun y => χ (a y) / χ (a' y), by simpa only [map_one] using k1Impl 1⟩, fun x y => ?_⟩, by simpa only [map_zero] using k1Impl 0,
    fun x y => ?_⟩, k1Impl⟩
  · exact (k _ (a x * a y) (a' x * a' y) (by simp [z]) (by simp only [map_mul, ← q]; ring)).trans (by
      simp only [map_mul, div_mul_div_comm])
  · exact (k _ (a x * a' y + a' x * a y) (a' x * a' y) (by simp [z]) (by simp only [map_add, map_mul, ← q]; ring)).trans (by
      simp only [map_add, map_mul, div_add_div _ _ (n (z x)) (n (z y))])
theorem tagIdentity_2 (u' : m.valuationInProof V w') {y : T.Ω} (h : ∃ a b : m.A V ⊤, b ∉ m.aevalIdentity_2 V ⊤ ∧ y * T.ι b.1 = T.ι a.1) : y ∈ w' :=
  h.elim fun a ⟨_, q⟩ => aInProof (u'.mvPolynomialIdentity q.1) (by rw [mul_comm, q.2]; exact (u' a).1)
theorem submoduleGtDistBound (t : AlgebraicNumbersImpl) : submoduleInProof_23 V fun K _ => ∀ u, distBound_5 T t ∈ KInProof T K u := ⟨.adjoin ℚ {t.1}, IntermediateField.adjoin.finiteDimensional
  (mem_algebraicClosure_iff.1 t.2).isIntegral, fun _ l _ _ _ _ _ _ _ => Subfield.subset_closure
    ⟨_, .inl ⟨t, ⟨trivial, l (IntermediateField.mem_adjoin_simple_self _ _)⟩, rfl⟩, rfl⟩⟩
theorem topMembership_10 (Φ : T.R ≃ₐ[AlgebraicNumbersImpl] T.R) {u : Set T.R} (h : ∀ i, Φ (m.z i) ∈ u) (a : m.A V ⊤) : T.ι (Φ a.1) ∈ KInProof T ⊤ u :=
  m.powBoundInProof_5 (S := (KInProof T ⊤ u).toSubring.comap (T.ι.comp (Φ : T.R →+* T.R))) (fun c _ => Subfield.subset_closure
    ⟨_, .inl ⟨c, ⟨trivial, trivial⟩, (Φ.commutes c).symm⟩, rfl⟩) (fun i => subfieldSubsetClosureMem_2 (h i)) a.2

theorem mvPolynomialEqZero_21 (G : TwoFamGenSymData m V p) {y : T.R} (h : T.matrixInProof_16 1 y) : ∃ (N : ℕ) (c : ℕ → m.A V ⊤), (∀ i, T.matrixInProof_16 (N - i) (c i).1) ∧
    (∃ i ≤ N, c i ∉ m.aevalIdentity_2 V ⊤) ∧ ∑ i ∈ range (N + 1), (c i).1 * y ^ i = 0 := by
  obtain ⟨_, _, _, -, g⟩ := G.2
  obtain ⟨P, a, b, c⟩ := m.existsMvPolynomialAeval_2 y
  choose d t t1 t2 using fun i => g.mvPolynomialEqSubtype (gamMembership_2 (c i).1 (P.natDegree - i))
  obtain ⟨j, j0Impl, j1Impl⟩ := evalIff V (fun i : Fin (P.natDegree + 1) => (d i).1) ⟨.last _, fun z => by
    simpa [show d P.natDegree = 0 from Subtype.ext z, a.coeff_natDegree] using t2 P.natDegree⟩
  have e : ∀ i, algebraMap AlgebraicNumbersImpl T.R (d i / d j) * (t i).1 = algebraMap AlgebraicNumbersImpl T.R (d j)⁻¹ * (T.gam (P.coeff i)).coeff (P.natDegree - i) :=
    fun i => by rw [t2, Algebra.smul_def, div_eq_inv_mul, map_mul, mul_assoc]
  refine ⟨P.natDegree, fun i => if h : i < P.natDegree + 1 then ⟨_, m.supportedMembership (c := d i / d j) (j1Impl ⟨i, h⟩)⟩ * t i else 0, fun i => ?_,
    ⟨j, j.is_le, by
      have := t1 j
      rw [← one_mul (t j)] at this
      simp only [j.2, dif_pos, div_self (show d j ≠ 0 from fun z => j0Impl (congrArg _ z)), map_one]
      exact this⟩, ?_⟩
  · simp only
    split_ifs
    · simpa [← e] using totalDegreeLeC (matrixAlgebraMap (d j)⁻¹) (matrixGam (P.coeff i) (P.natDegree - i))
    · exact fun s x => by simp
  have := congrArg (fun f => algebraMap AlgebraicNumbersImpl T.R (d j)⁻¹ * (T.gam f).coeff P.natDegree) b
  simp only [Polynomial.eval_eq_sum_range, map_sum, map_mul, map_pow, gamEqMonomial h, Polynomial.monomial_pow, Polynomial.finsetSum_coeff,
    mul_sum, one_mul, map_zero, Polynomial.coeff_zero, mul_zero] at this
  refine (sum_congr rfl fun i k => ?_).trans this
  simp only [dif_pos (mem_range.1 k)]
  rw [Subring.coe_mul, e, mul_assoc, ← Polynomial.coeff_mul_monomial,
    Nat.sub_add_cancel (mem_range_succ_iff.1 k)]

theorem maximalIdealEqLog (le : SubringSubCondition) (ins : SubmoduleCompletionExplicitCondition_2) {s g Φ s' Φ' x'} (c : addSubgroupInProof_2 m m' V p s g Φ) (c' : addSubgroupInProof_2 m' m V p s' g⁻¹ Φ')
    (h' : submoduleInProof_25 m' m V s' g⁻¹ x') (u' : m'.valuationInProof V (bkImpl Φ w)) (z : ∃ i, w.valuation (T.ι (m.z i)) = 1) :
    (submoduleInProof_23 V fun K π => ∀ y ∈ KInProof T K (.range m.z ∪ zzImpl m' Φ), y ∈ w → ∃ a ∈ KInProof T K (.range m.z), w.valuation (y - a) ≤ w.valuation (distBound_5 T π)) ∧
    (submoduleInProof_23 V fun K π => TotalDegreeTopCondition (KInProof T K (zzImpl m' Φ)) (KInProof T K (zzImpl m' Φ ∪ .range m.z)) (p + 1) ∧ ∀ w, m'.valuationInProof V (bkImpl Φ w) →
      LieSubtypeCondition (KInProof T K (zzImpl m' Φ)) w (distBound_5 T π) ∧ ∀ y ∈ KInProof T K (zzImpl m' Φ), y ∈ w → ∃ a b : m'.A V ⊤, b ∉ m'.aevalIdentity_2 V ⊤ ∧ y * T.ι (Φ b.1) = T.ι (Φ a.1)) ∧
    ∀ w', m'.valuationInProof V (bkImpl Φ w') → (∃ i, w'.valuation (T.ι (m.z i)) = 1) → ∀ y ∈ KInProof T ⊤ (.range m.z ∪ zzImpl m' Φ), y ∈ w → y ∈ w' := by
  obtain ⟨-, G, G', -⟩ := c.valuationLtOne
  have p1 := G.1.one_lt
  obtain ⟨u, aevalMemSubmodule⟩ := (ins T m m' V p s g Φ c).2.1 w u' z
  refine ⟨?_, (and_iff_left_of_imp fun H w' v' z' y a => ?_).2 (submoduleInProof_399 (le.2 T m' V p G' _ (comapMembership_3 (m' := m) g⁻¹) (zzImpl m Φ.symm) (by
    rintro _ ⟨i, rfl⟩ γ q; exact subEqZeroMatrixMembershipEq (applySymmApplySymmApplyApply c.pb.1) q (m.fMembership_2 i)) (Set.finite_range _)) fun K π ⟨d, q⟩ => ⟨?_, fun w u => ⟨?_, fun y a b => ?_⟩⟩)⟩
  · obtain ⟨w₂, v, z₂⟩ := (ins T m' m V p s' g⁻¹ Φ' c').2.2 x' h'
    let t : AlgebraicNumbersImpl := ⟨_, inv_mem (mul_mem c'.pb.2.1 c.pb.2.1)⟩
    have e : ∀ j, T.ι (Φ'.symm (m'.z j)) = distBound_5 T t * T.ι (Φ (m'.z j)) := fun j => (congrArg _ (fIdentity_2 fun x => by
      rw [map_mul, applySymmApplySymmApplyApply c'.pb.1, c.pb.1, inv_inv, mulIdentity_93, mulIdentity_93, AlgHom.commutes, show algebraMap AlgebraicNumbersImpl ℂ t = (s'.1 * s.1)⁻¹ from rfl,
        Units.val_inv_eq_inv_val]
      field_simp)).trans (map_mul _ _ _)
    have t1 : w.valuation (distBound_5 T t) < 1 := (u.valuationIff_11 t).2 (by
      have a := c.pb.2.2
      have b := c'.pb.2.2
      rw [map_mul, map_pow] at a b
      rw [show t.1 = (s'.1 * s.1)⁻¹ from rfl, map_inv₀, map_mul, mul_inv, inv_eq_of_mul_eq_one_right a, inv_eq_of_mul_eq_one_right b,
        ← pow_add]
      exact pow_lt_one₀ zero_le (inrLeValuation G) (by have := T.kpos; omega))
    refine submoduleInProof_399 (submoduleGt_36 (submoduleGt_36 (submoduleGt_36 (submoduleGtDistBound (T := T) t) aevalMemSubmodule) ((ins T m' m V p s' g⁻¹ Φ' c').2.1 w₂ v z₂).2) (le.2 T m V p G _ (comapMembership_3 (m' := m') g)
      (zzImpl m' Φ) (by rintro _ ⟨i, rfl⟩ γ q; exact subEqZeroMatrixMembershipEq c.pb.1 q (m'.fMembership_2 i)) (Set.finite_range _)))
      fun K π ⟨⟨⟨arithmeticSchemeSetting, r1⟩, r2⟩, d, q⟩ y a b => by_contra fun n => ?_
    rw [← wIdentity_22 (Φ := Φ') (w := w₂)] at r2
    obtain ⟨-, addBound, j, zMod_4⟩ := toRingHomInProof_2 (ex Φ'.symm) r2
    simp only [toRingHomIdentity_2, Set.image_union, ← Set.range_comp, Function.comp_def, algebraicNumbersDistBoundEq, Φ'.symm_apply_apply] at addBound zMod_4
    have cardSubmodule := v.int ((ins T m' m V p s' g⁻¹ Φ' c').1 j)
    have periodPairWeierstrassP_2 : T.ι (Φ'.symm (m'.z j)) ∈ KInProof T K (.range m.z ∪ zzImpl m' Φ) := e j ▸ mul_mem (arithmeticSchemeSetting _) (subfieldSubsetClosureMem_2 (.inr ⟨j, rfl⟩))
    obtain ⟨x0, -, x1⟩ := valuationIffCoeff.1 ((le1Impl cardSubmodule).antisymm (sub_zero (T.ι _) ▸ zMod_4 0 (zero_mem _)))
    have l := c'.le
    rw [inv_inv, ixImpl] at l
    have := addLeN_8 d (fun a b => ⟨fun k => tagIdentity_2 v ((q w u).2 a b k), fun k => tagIdentity_2 u ((q _ v).2 a b k)⟩)
      (fun k => (maximalIdealIff.1 (e j ▸ small t1 (iffIffValuation.1 (u' (onePointSubfield m' V j)).1))).elim x0 fun n => n ((k _ (inv_mem periodPairWeierstrassP_2)).2 x1))
      (algebraicIndependentElim_2 a b fun a' k => not_lt.1 fun l => n ⟨a', k, r1.1 _ (Set.union_comm _ _ ▸ sub_mem a (d.1 k)) l⟩)
      (powGt_91 G.1 (mvPolynomialInProof_42 G v) periodPairWeierstrassP_2 cardSubmodule (addBound _ (subfieldSubsetClosureMem_2 (.inr ⟨j, rfl⟩)) cardSubmodule) zMod_4)
    omega
  · obtain ⟨v, ra'⟩ := (ins T m m' V p s g Φ c).2.1 w' v' z'
    obtain ⟨K, π, ⟨⟨d, q⟩, ⟨-, r1, i, r2⟩, -, addBound, j, zMod_4⟩, adjoinRootRoot⟩ := le.1 T V p _ G.1 (inrLeValuation G) (submoduleGt_36 H (submoduleGt_36 aevalMemSubmodule ra')) 1 _ _
      fun _ => Set.union_comm _ _ ▸ a
    have elimMono : ∀ {w w'}, m'.valuationInProof V (bkImpl Φ w) → m'.valuationInProof V (bkImpl Φ w') → ∀ a ∈ KInProof T K (zzImpl m' Φ), a ∈ w → a ∈ w' := fun u v a b k =>
      ((q _ u).2 a b k).elim fun a₁ ⟨b₁, e⟩ => aInProof ((le1Impl (iffIffValuation.1 (v b₁).1)).eq_of_not_lt (mt (valuationIff_17.symm.trans (v b₁).2).1 e.1))
        (by rw [mul_comm, e.2]; exact iffIffValuation.1 (v a₁).1)
    have lowOnePoint := fun i => subfieldSubsetClosureMem_2 (K := K) (u := zzImpl m' Φ ∪ .range m.z) (.inr ⟨i, rfl⟩)
    refine (not_not.1 (fun n => ?_ : ¬ ¬ ∀ y ∈ KInProof T K _, y ∈ w ↔ y ∈ w') y (adjoinRootRoot 0)).1
    have := addLeN_8 d (fun a b => ⟨elimMono u' v' a b, elimMono v' u' a b⟩) n (powGt_91 G.1 (mvPolynomialInProof_42 G u) (lowOnePoint i) (u (onePointSubfield m V i)).1 (r1 _ (lowOnePoint i) (u (onePointSubfield m V i)).1) r2)
      (powGt_91 G.1 (mvPolynomialInProof_42 G v) (lowOnePoint j) (v (onePointSubfield m V j)).1 (addBound _ (lowOnePoint j) (v (onePointSubfield m V j)).1) zMod_4)
    omega
  · simpa only [toRingHomIdentity_2, Set.image_union, ← Set.range_comp, Function.comp_def, Φ.apply_symm_apply] using
      degreeIdentity (ex Φ) (supportIdentitySumLeSumLe d c.le)
  · simpa only [toRingHomIdentity_2, distBoundIdentity_17, ← Set.range_comp, Function.comp_def] using toRingHomInProof_5 (ex Φ) (q _ u).1
  · rw [zzImpl, ← Function.comp_def, Set.range_comp, ← toRingHomIdentity_2] at a
    obtain ⟨y, a, rfl⟩ := a
    exact ((q _ u).2 y a b).imp fun a₁ => .imp fun b₁ => .imp_right fun e => by rw [← algebraicNumbersDistBoundEq, ← algebraicNumbersDistBoundEq, ← e, map_mul]; rfl

theorem valuationBound_13 (normedFieldEqNorm : cardOnePoint) (le : SubringSubCondition) (ins : SubmoduleCompletionExplicitCondition_2) (coeffIffRange : IsOfFinAddOrderLinearIndependent) : submoduleSubmodule_2 := by
  intro T m m' V p κ κ' _ _ r r' G G' R R' s g Φ s' Φ' x x' c c' h h'
  obtain ⟨int, i2Impl, i3Impl⟩ := ins T m m' V p s g Φ c
  obtain ⟨w, u', z⟩ := i3Impl x h
  obtain ⟨u, aevalMemSubmodule⟩ := i2Impl w u' z
  obtain ⟨f1, f2, f3Impl⟩ := maximalIdealEqLog le ins c c' h' u' z
  let ρ : m.A V ⊤ →+* w := (T.ι.comp (m.A V ⊤).subtype).codRestrict w fun a => (u a).1
  let ρ' : m'.A V ⊤ →+* w := ((T.ι.comp (Φ : T.R →+* T.R)).comp (m'.A V ⊤).subtype).codRestrict w fun a => iffIffValuation.1 (u' a).1
  obtain ⟨e, he⟩ := detIdentity_2 R ((residue w).comp ρ) fun a => (valuationEqOne_14 _).trans (u a).2
  obtain ⟨e', heImpl⟩ := detIdentity_2 R' ((residue w).comp ρ') fun a => (valuationEqOne_14 _).trans (valuationIff_17.symm.trans (u' a).2)
  have cg : ∀ {y : w} {a : T.Ω} (l : w.valuation (y - a) < 1), ∃ a' : w, a'.1 = a ∧ residue w a' = residue w y := fun {y a} l =>
    ⟨y - ⟨_, constantCoeffIff l⟩, by simp, by rw [map_sub, (valuationEqOne_14 ⟨_, constantCoeffIff l⟩).2 l, sub_zero]⟩
  have totalDegreeIffEval : ∀ {m : T.AlgebraicNumbersMatrixIntermediate} {κ : Type} [Field κ] {r : m.A V ⊤ →+* κ} {ρ : m.A V ⊤ →+* w} {e : κ →+* ResidueField w}, mvPowerSeries r →
      (∀ a, e (r a) = residue w (ρ a)) → (∀ y : w, (∃ a b, b ∉ m.aevalIdentity_2 V ⊤ ∧ y.1 * ρ b = ρ a) → ∃ b, e b = residue w y) ∧
      ∀ L : Subfield T.Ω, (∀ a, (ρ a).1 ∈ L) → ∀ b, ∃ y : w, y.1 ∈ L ∧ residue w y = e b := fun {m κ _ r ρ e} R he =>
    ⟨fun y ⟨a, b, n, q⟩ => ⟨r a / r b, by
      rw [map_div₀, div_eq_iff ((map_ne_zero e).2 (mt (R.1 b).1 n)), he, he, ← map_mul]; exact congrArg _ (Subtype.ext q.symm)⟩,
    fun L l b => by
      obtain ⟨a, a', n, q⟩ := mvPolynomialEqEval R b
      have n' := (map_ne_zero e).2 n
      obtain ⟨u0, -, u⟩ := valuationIffCoeff.1 ((le1Impl (ρ a').2).eq_of_not_lt (mt (valuationEqOne_14 _).2 (he a' ▸ n')))
      refine ⟨ρ a * ⟨_, u⟩, mul_mem (l a) (inv_mem (l a')), mul_right_cancel₀ n' ?_⟩
      rw [← map_mul, q, he, he, ← map_mul]
      exact congrArg _ (Subtype.ext (inv_mul_cancel_right₀ u0 _))⟩
  have hEvalAeval := topMembership_10 Φ (m := m') (V := V) (u := .range m.z ∪ zzImpl m' Φ) fun i => .inr ⟨i, rfl⟩
  have hTopMembershipIdentity := topMembership_10 .refl (V := V) (u := zzImpl m' Φ ∪ .range m.z) fun i => .inr ⟨i, rfl⟩
  choose φ₀ h₀ using fun b => show ∃ b₀, e b₀ = e' b by
    obtain ⟨y, a, q⟩ := (totalDegreeIffEval R' heImpl).2 _ hEvalAeval b
    obtain ⟨K, π, ⟨k, -, l⟩, adjoinRootRoot⟩ := le.1 T V p _ G.1 (inrLeValuation G) (submoduleGt_36 f1 (le.2 T m V p G _ m.op.1 ∅ (by simp) (by simp))) 1 _ _ fun _ => a
    obtain ⟨_, a1, a2⟩ := k y (adjoinRootRoot 0) y.2
    obtain ⟨a, rfl, a3⟩ := cg (a2.trans_lt (l w u).1.2.2.1)
    exact q ▸ a3 ▸ (totalDegreeIffEval R he).1 a ((l w u).2 a a1 a.2)
  let φ : κ' →+* κ := ⟨⟨⟨φ₀, e.injective (by simp [h₀])⟩, fun a b => e.injective (by simp [h₀])⟩, e.injective (by simp [h₀]),
    fun a b => e.injective (by simp [h₀])⟩
  replace h₀ : ∀ b, e (φ b) = e' b := h₀
  clear_value φ
  have mvPolynomialIffValuation : ∀ a' a b, φ (r' a') * r b = r a ↔ w.valuation (T.ι (Φ a'.1 * b.1 - a.1)) < 1 := fun a' a b => by
    rw [← e.injective.eq_iff, map_mul, h₀, he, he, heImpl, ← sub_eq_zero, map_sub, map_mul]
    have := valuationEqOne_14 (ρ' a' * ρ b - ρ a)
    rwa [map_sub, map_mul] at this
  have lv := fun (y : T.Ω) a => le.1 T V p _ G.1 (inrLeValuation G) (submoduleGt_36 f2 aevalMemSubmodule) 1 (fun _ => zzImpl m' Φ ∪ .range m.z) (fun _ => y) fun _ => a
  obtain ⟨i, hi⟩ : ∃ i, ∀ b, φ b ≠ r (onePointSubfield m V i) := by
    by_contra! H
    choose b hb using H
    choose y y1Impl y2 using fun i => (totalDegreeIffEval R' heImpl).2 _ (topMembership_10 Φ (u := zzImpl m' Φ) fun i => ⟨i, rfl⟩) (b i)
    obtain ⟨K, π, ⟨-, -, i, k⟩, adjoinRootRoot⟩ := le.1 T V p _ G.1 (inrLeValuation G) aevalMemSubmodule _ _ _ fun i => y1Impl ((Fintype.equivFin _).symm i)
    refine (k (y i) (by simpa using adjoinRootRoot (Fintype.equivFin _ i))).not_gt ((valuationEqOne_14 (ρ (onePointSubfield m V i) - y i)).1 ?_)
    rw [map_sub, y2, ← h₀, hb, he]
    exact sub_self _
  have cs : ∀ (c : AlgebraicNumbersImpl) k, φ (r' ⟨_, m'.supportedMembership (c := c) k⟩) = r ⟨_, m.supportedMembership k⟩ := fun c k =>
    (mul_one _).symm.trans (map_one r ▸ (mvPolynomialIffValuation _ _ 1).2 (by simp))
  refine ⟨φ, c.pb.1, ⟨w, u, u', mvPolynomialIffValuation⟩, ⟨fun j => ?_, ⟨le_top, fun k => r (onePointSubfield m V i) ^ k.1, fun b _ => ?_⟩, Set.Subset.antisymm ?_ ?_⟩,
    ⟨fun b => ?_, fun n => (n _).elim hi⟩, int, fun γ a γ' a' Ξ x I τ ξ ⟨k, ⟨c₀, hc, k₀⟩, t⟩ k' b' => ?_⟩
  · obtain ⟨N, d, d1, ⟨i, d2⟩, d3⟩ := mvPolynomialEqZero_21 G (y := Φ (m'.z j)) fun t x => by
      simp only [c.pb.1 _, T.mvPolynomialNeAeval, smul_comm s t]; exact m'.z1Impl j t _
    refine infiniteOfInjective_4 R G d d1 ⟨i, d2.1, mt (R.1 _).1 d2.2⟩ (e.injective ?_)
    simp only [map_sum, map_mul, map_pow, h₀, he, heImpl, RingHom.comp_apply, map_zero]
    simp only [← map_pow, ← map_mul, ← map_sum]
    exact (congrArg _ (Subtype.ext ((map_sum w.subtype _ _).trans (.trans (sum_congr rfl fun _ _ => by
      simp only [map_mul, map_pow]; rfl) ((map_sum T.ι _ _).symm.trans ((congrArg T.ι d3).trans (map_zero _))))))).trans (map_zero _)
  · obtain ⟨y, a, q⟩ := (totalDegreeIffEval R he).2 _ hTopMembershipIdentity b
    obtain ⟨K, π, ⟨⟨d, l⟩, -, k, -⟩, adjoinRootRoot⟩ := lv y a
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero G.1.ne_zero
    have lowOnePoint := subfieldSubsetClosureMem_2 (K := K) (u := zzImpl m' Φ ∪ .range m.z) (.inr ⟨i, rfl⟩)
    obtain ⟨a, a1, a2⟩ := k _ lowOnePoint (ρ (onePointSubfield m V i)).2
    obtain ⟨d, d1, d2⟩ := ((valuationBound_65 G.1 d (l w u').1 (mvPolynomialInProof_42 G u) ⟨lowOnePoint, (ρ (onePointSubfield m V i)).2⟩ a1 a2 fun a a1 => not_lt.1 fun n => by
      obtain ⟨a, rfl, a3⟩ := cg (y := ρ (onePointSubfield m V i)) n
      obtain ⟨b, q⟩ := (totalDegreeIffEval R' heImpl).1 a ((l w u').2 a a1 a.2)
      exact hi b (e.injective (by rw [h₀, q, a3, he]; rfl))).2 y (adjoinRootRoot 0) y.2).2
    choose t ht using fun k => (totalDegreeIffEval R' heImpl).1 ⟨_, (d1 k).2⟩ ((l w u').2 _ (d1 k).1 (d1 k).2)
    obtain ⟨a, a3, a4Impl⟩ := cg d2
    refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun k => ⟨φ (t k), _, rfl⟩, e.injective ?_⟩
    simp only [Subfield.smul_def, smul_eq_mul, map_sum, map_mul, map_pow, h₀, ht, he, ← q, ← a4Impl, RingHom.comp_apply]
    simp only [← map_pow (residue w), ← map_mul, ← map_sum]
    exact congrArg _ (Subtype.ext ((map_sum w.subtype _ _).trans (by rw [a3, smImpl, sum_range]; rfl)))
  · rintro _ ⟨_, ⟨⟨_, _⟩, ⟨c, k, rfl⟩, rfl⟩, rfl⟩
    exact ⟨_, ⟨c, k, rfl⟩, (cs c k.1).symm⟩
  · rintro _ ⟨⟨_, _⟩, ⟨c, k, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, ⟨c, k, rfl⟩, rfl⟩, cs c k.1⟩
  · obtain ⟨y, a, q⟩ := (totalDegreeIffEval R he).2 _ hTopMembershipIdentity b
    obtain ⟨K, π, ⟨⟨-, l⟩, -, k, -⟩, adjoinRootRoot⟩ := lv y a
    obtain ⟨_, a1, a2⟩ := k _ (adjoinRootRoot 0) y.2
    obtain ⟨a, rfl, a3⟩ := cg (y := y ^ p) a2
    exact ((totalDegreeIffEval R' heImpl).1 a ((l w u').2 a a1 a.2)).imp fun b' q' => e.injective (by rw [h₀, q', a3, map_pow, map_pow, q])
  have fx : ∀ f : m.A V ⊤, T.ρ γ⁻¹ f = f := fun f => m.fMembership_3 f.2 _ (inv_mem a)
  have ev : ∀ f, T.ev (γ • x) f = T.ev x (T.ρ γ⁻¹ f) := fun f => by rw [smulInvSmulMulIdentityEq, inv_inv]
  have e1 : Ξ b' = T.ρ γ⁻¹ (Φ b') := fIdentity_2 fun x => by
    rw [ξ, smulInvSmulMulIdentityEq, c.pb.1, inv_inv, ← T.algebraicNumbersIdentity γ' _ (s • g • γ • x), m'.fMembership_3 b'.2 _ a', T.mvPolynomialNeAeval, mul_smul, mul_smul]
  have key : ∀ f, T.ι f ∈ KInProof T ⊤ (.range m.z ∪ zzImpl m' Φ) → T.ι f ∈ w → subringInProof_21 V (τ (T.ρ γ⁻¹ f)) := fun f b₁ b₂ =>
    coeffIffRange T m m' V p s g Φ c int f b₁ (fun w' v' z' => ⟨(i2Impl w' v' z').1, f3Impl w' v' z' _ b₁ b₂, (maximalIdealEqLog le ins c c' h' v' z').1⟩) (γ • x) I
      (τ.comp (T.ρ γ⁻¹)) ⟨k.smul a, ⟨c₀, hc, by rwa [ev, fx ⟨_, arithmeticMemR G c₀ I⟩]⟩, fun f => (t.1 _).trans (ev f).symm, fun b =>
        (congrArg τ (fx (onePointSubfield m V _))).trans ((t.2 b).trans (by rw [ev, show T.ρ γ⁻¹ (m.z (I b)) = m.z (I b) from fx (onePointSubfield m V _)]))⟩
      (by simpa [T.mvPolynomialNeAeval, mul_smul] using k'.smul (inv_mem a'))
  refine ⟨e1 ▸ key _ (hEvalAeval b') (ρ' b').2, fun a b q => ?_⟩
  rw [e1, ← fx a, ← fx b, ← map_mul, ← map_sub]
  have L1 : T.ι (Φ b' * b - a) ∈ KInProof T ⊤ (.range m.z ∪ zzImpl m' Φ) := by
    rw [map_sub, map_mul]
    exact sub_mem (mul_mem (hEvalAeval b') (Set.union_comm _ _ ▸ hTopMembershipIdentity b)) (Set.union_comm _ _ ▸ hTopMembershipIdentity a)
  rw [mvPolynomialIffValuation] at q
  generalize Φ b' * b - a = F at q L1
  obtain ⟨t, ht⟩ := (normedFieldEqNorm T m V p G).2.2 w u (T.ι F)
  obtain rfl | t0 := eq_or_ne t 0
  · obtain rfl : F = 0 := by simpa [uniformPoints_8] using ht
    exact fun μ => by simp
  have e2 : T.ι (algebraMap AlgebraicNumbersImpl T.R t⁻¹ * F) = T.ι F / distBound_5 T t := by rw [map_mul, ← RingHom.comp_apply, map_inv₀, div_eq_inv_mul]; rfl
  have := key _ (by
    rw [map_mul]; exact mul_mem (Subfield.subset_closure ⟨_, .inl ⟨_, ⟨trivial, trivial⟩, rfl⟩, rfl⟩) L1) (e2 ▸ natDegreeBound ht.le)
  rw [← Algebra.smul_def, map_smul, map_smul] at this
  intro μ
  simpa [Algebra.smul_def, algebraMapIdentity_45, t0] using small ((u.valuationIff_11 t).1 (ht ▸ q)) (this μ)

end PureShimura.IntegralExpansions.P
