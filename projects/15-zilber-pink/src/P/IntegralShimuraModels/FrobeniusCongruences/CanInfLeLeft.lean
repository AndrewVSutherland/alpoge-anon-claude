import P.IntegralShimuraModels.FrobeniusCongruences.MvPowerSeriesIffOfEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.FrobeniusCongruences
open PureShimura.GradedRingModels PureShimura.IntegralExpansions PureShimura.IntegralExpansions.P PureShimura.HeckeFrobenius
open PureShimura.GradedRingModels.subgroupInProof hiding X ext
open LieSubmoduleSubmoduleCondition_2 (valuationSubringTotalDegree)
variable {T : subgroupInProof} {m : T.AlgebraicNumbersMatrixIntermediate} {V : ValuationSubring ℂ} {p j N : ℕ} {f : T.R} {w w' : ValuationSubring T.Ω} {A : Subgroup T.G} {g γ β : T.G}
  {s s' : ℂˣ} {Φ Φ' : valuationSubringArithmeticAction T} {x : T.X} {I : toLexInProof m} {τ : matrixInProof_7 T} {𝓗 : Set T.G}

theorem sumEqZero_36 (G : TwoFamGenSymData m V p) {ι : Type} [Fintype ι] (y : ι → T.R) (a : ∀ i, y i ∈ T.aevalEqU (m.Γ ⊓ cjImpl g m.Γ) ∧ T.matrixInProof_16 j (y i))
    (n : ixImpl m m g⁻¹ < Fintype.card ι) : ∃ (k : ℕ) (c : ι → m.A V ⊤), (∀ i, T.matrixInProof_16 k (c i).1) ∧ (∃ i, c i ∉ m.aevalIdentity_2 V ⊤) ∧
      ∀ s Φ, PbImpl s g Φ → ∑ i, Φ (c i).1 * y i = 0 := by
  obtain ⟨k, c, d, u, e⟩ := rel G (subringMembership_14 g⁻¹) (fun i => T.ρ g (y i)) (fun i => ⟨fun γ l => by
    rw [← mulIdentity_26, show γ * g = g * (g⁻¹ * γ * g⁻¹⁻¹) by group, mulIdentity_26,
      (a i).1 (g⁻¹ * γ * g⁻¹⁻¹) ⟨l.2, show g * (g⁻¹ * γ * g⁻¹⁻¹) * g⁻¹ ∈ m.Γ by simpa [mul_assoc] using l.1⟩], matrixInProof_130 (a i).2⟩)
    (by rwa [Subgroup.inf_relIndex_left])
  refine ⟨k, c, d, u, fun s Φ b => gEqZero_2 fun x => ?_⟩
  have := congrArg (fun f => s.1 ^ k * T.ev (g • x) f) e
  simp only [map_sum, map_mul, T.algebraicNumbersIdentity, map_zero, mul_zero, Finset.mul_sum, b _ _] at this ⊢
  exact (Finset.sum_congr rfl fun i _ => by rw [← mul_assoc]; exact congrArg (· * _) (d i s _)).trans this
theorem RingExpCharProveClosedDistance.le (G : TwoFamGenSymData m V p) (b : PbImpl s g Φ) (h : RingExpCharProveClosedDistance m V p Φ w) : p ^ T.n ≤ ixImpl m m g⁻¹ := le_of_not_gt fun n => by
  obtain ⟨-, -, d, μ, a, h⟩ := h
  obtain ⟨k, c, e, ⟨i, u⟩, r⟩ := sumEqZero_36 G μ (fun i => ⟨wMemSubmodule inf_le_left (m.fMembership_3 (a i).1), (a i).2⟩) (by simpa using n)
  exact u (h k c e (by simp [r s Φ b]) i)
theorem totalDegreeEqZero_2 (G : TwoFamGenSymData m V p) (n : ixImpl m m g⁻¹ < 2 * p ^ T.n) {d d' e e' : ℕ} {μ μ' : (Fin T.n → Fin p) → T.R} {u u' : T.R}
    (a : ∀ i, μ i ∈ m.A V ⊤ ∧ T.matrixInProof_16 d (μ i)) (a' : ∀ i, μ' i ∈ m.A V ⊤ ∧ T.matrixInProof_16 d' (μ' i)) (b : u ∈ T.aevalEqU (m.Γ ⊓ cjImpl g m.Γ))
    (b' : u' ∈ T.aevalEqU (m.Γ ⊓ cjImpl g m.Γ)) (l : T.matrixInProof_16 e u) (l' : T.matrixInProof_16 e' u') (q : d' + e' = d + e) : ∃ (k : ℕ) (c c' : _ → m.A V ⊤),
      (∀ i, T.matrixInProof_16 k (c i).1) ∧ (∀ i, T.matrixInProof_16 k (c' i).1) ∧ ((∀ i, c i ∈ m.aevalIdentity_2 V ⊤) → ¬ ∀ i, c' i ∈ m.aevalIdentity_2 V ⊤) ∧ ∀ s Φ, PbImpl s g Φ →
        T.ι u * T.ι (∑ i, Φ (c i).1 * μ i) = -(T.ι u' * T.ι (∑ i, Φ (c' i).1 * μ' i)) := by
  obtain ⟨k, c, h, ⟨i, v⟩, r⟩ := sumEqZero_36 G (j := d + e) (Sum.elim (μ · * u) (μ' · * u')) (by
    rintro (i | i)
    exacts [⟨(subgroupRingAut _).mul_mem (wMemSubmodule inf_le_left (m.fMembership_3 (a i).1)) b, totalDegreeLeC (a i).2 l⟩,
      ⟨(subgroupRingAut _).mul_mem (wMemSubmodule inf_le_left (m.fMembership_3 (a' i).1)) b', q ▸ totalDegreeLeC (a' i).2 l'⟩]) (by simpa [two_mul] using n)
  refine ⟨k, c ∘ .inl, c ∘ .inr, fun _ => h _, fun _ => h _, fun y z => v (i.rec y z), fun s Φ b => eq_neg_of_add_eq_zero_left ?_⟩
  rw [← map_mul, ← map_mul, ← map_add, ← map_zero T.ι, ← r s Φ b, Fintype.sum_sum_type, Finset.mul_sum, Finset.mul_sum]
  congr 2 <;> exact Finset.sum_congr rfl fun _ _ => by simp only [Function.comp, Sum.elim_inl, Sum.elim_inr]; ring
theorem valuationStrictBound_10 (u : m.valuationInProof V w) (v : m.valuationInProof V (bkImpl Φ w)) {ι : Type} [Fintype ι] {μ : ι → T.R} (a : ∀ i, μ i ∈ m.A V ⊤) (c : ι → m.A V ⊤) :
    T.ι (∑ i, Φ (c i).1 * μ i) ∈ w ∧ ((∀ i, c i ∈ m.aevalIdentity_2 V ⊤) → w.valuation (T.ι (∑ i, Φ (c i).1 * μ i)) < 1) := by
  simp only [map_sum, map_mul T.ι]
  exact ⟨sum_mem fun i _ => mul_mem (iffIffValuation.1 (v _).1) (u ⟨_, a i⟩).1, fun h => w.valuation.map_sum_lt one_ne_zero fun i _ =>
    small (valuationIff_17.1 ((v _).2.2 (h i))) (u ⟨_, a i⟩).1⟩
theorem starIdentity (G : TwoFamGenSymData m V p) (n : ixImpl m m g⁻¹ < 2 * p ^ T.n) (b : PbImpl s g Φ) (b' : PbImpl s' g Φ') (h : RingExpCharProveClosedDistance m V p Φ w) (h' : RingExpCharProveClosedDistance m V p Φ' w')
    (a : f ∈ T.aevalEqU (m.Γ ⊓ cjImpl g m.Γ)) (l : T.matrixInProof_16 j f) (o : T.ι f ∈ w) (k : w'.valuation (T.ι f) < 1) : w.valuation (T.ι f) < 1 := by
  obtain ⟨u, v, d, μ, r, h⟩ := h
  obtain ⟨u', v', d', μ', r', h'⟩ := h'
  obtain ⟨i, z⟩ := valuationEqOne_41 G u
  have z' : w'.valuation (T.ι (m.z i)) = 1 := u'.mvPolynomialIdentity (a := onePointSubfield m V i) fun y => ((u _).2.2 y).ne z
  have t := fun k => (subgroupRingAut _).pow_mem (wMemSubmodule (H := m.Γ) (A := m.Γ ⊓ cjImpl g m.Γ) inf_le_left (m.fMembership_2 i)) k
  obtain ⟨e, c, c', d1, d2, q, y⟩ := totalDegreeEqZero_2 G n r r' ((subgroupRingAut _).mul_mem a (t d')) (t (d + j)) (totalDegreeLeC l (matrixInProof_301 i d')) (matrixInProof_301 i (d + j)) (by ring)
  have s1 := h' e c' d2 (by
    have := small (small k (pow_mem (inrEqPow u' i) d')) (valuationStrictBound_10 u' v' (fun i => (r i).1) c).1
    rw [← map_pow, ← map_mul T.ι, y s' Φ' b'] at this
    simpa only [Valuation.map_neg, map_mul, map_pow, z', one_pow, one_mul] using this)
  refine valuationLtOne_10 o fun o => q (h e c d1 ?_) s1
  have := qNeAeval (pow_mem (inrEqPow u i) (d + j)) ((valuationStrictBound_10 u v (fun i => (r' i).1) c').2 s1)
  rw [← map_pow, ← Valuation.map_neg, ← y s Φ b] at this
  simpa only [map_mul, map_pow, z, o, one_pow, one_mul] using this
theorem logLeFinrank (h : valuationSubringTotalDegree m.Γ 𝓗 N) (a : g ∈ 𝓗) : ixImpl m m g⁻¹ < N ∧ ∀ β ∈ 𝓗, N ≤ ixImpl m m g⁻¹ + ixImpl m m β⁻¹ → ∃ γ ∈ m.Γ, β * γ * g⁻¹ ∈ m.Γ := by
  obtain ⟨h, S, n, k⟩ := h
  choose! t t1 t2 using k
  have e : ∀ a ∈ 𝓗, ∀ b ∈ 𝓗, t a = t b → a⁻¹ * b ∈ m.Γ := fun a x b y z => by
    simpa [mul_assoc, z] using mul_mem (inv_mem (t2 a x)) (t2 b y)
  let φ : ∀ β ∈ 𝓗, PosLinMonLinData m.Γ (cjImpl β⁻¹ m.Γ) → S := fun β b q => ⟨t (q.out * β), t1 _ (h β b _ q.out.2).1⟩
  have i : ∀ β b, Function.Injective (φ β b) := fun β b q q' z => by
    rw [← q.out_eq, ← q'.out_eq]
    exact QuotientGroup.eq.2 (show β⁻¹ * (q.out⁻¹ * q'.out : m.Γ) * β⁻¹⁻¹ ∈ m.Γ by
      simpa [mul_assoc] using e _ (h β b _ q.out.2).1 _ (h β b _ q'.out.2).1 (congrArg Subtype.val z))
  refine ⟨(Nat.card_le_card_of_injective _ (i g a)).trans_lt (by simpa using n), fun β b l => by_contra fun z => l.not_gt ?_⟩
  have := Finite.of_injective _ (i g a)
  have := Finite.of_injective _ (i β b)
  refine Nat.card_sum.symm.trans_lt ((Nat.card_le_card_of_injective _ ((i g a).sumElim (i β b) fun q q' y => z ⟨_,
    e _ (h β b _ q'.out.2).1 _ (h g a _ q.out.2).1 (congrArg Subtype.val y.symm), ?_⟩)).trans_lt (by simpa using n))
  simpa [mul_assoc] using mul_mem (inv_mem q'.out.2) q.out.2
theorem RingExpCharProveClosedDistance.valuationStrictBound (h : RingExpCharProveClosedDistance m V p Φ w) (a : γ ∈ m.Γ) (e : ∀ f ∈ m.A V ⊤, T.ρ γ (Φ' f) = Φ f) : RingExpCharProveClosedDistance m V p Φ' (bkImpl (T.ρ γ) w) := by
  obtain ⟨u, v, d, μ, r, h⟩ := h
  refine ⟨valuationInProof_23 u a, fun b => ?_, d, μ, r, fun k c l y => h k c l ?_⟩
  · simpa only [iffIffValuation, valuationIff_17, e _ b.2] using v b
  · simpa only [map_sum (T.ρ γ), map_mul (T.ρ γ), e _ (c _).2, m.fMembership_3 (r _).1 γ a] using valuationIff_17.1 y
theorem toPIdentity (G : TwoFamGenSymData m V p) (B : valuationSubringTotalDegree m.Γ 𝓗 (2 * p ^ T.n)) (a : g ∈ 𝓗) (a' : β ∈ 𝓗) (b : PbImpl s g Φ) (b' : PbImpl s' β Φ') (h : RingExpCharProveClosedDistance m V p Φ w)
    (h' : RingExpCharProveClosedDistance m V p Φ' w') : ∃ γ ∈ m.Γ, β * γ * g⁻¹ ∈ m.Γ ∧ ∀ j, ∀ f ∈ T.aevalEqU (m.Γ ⊓ cjImpl g m.Γ), T.matrixInProof_16 j f → T.ι f ∈ w →
      w'.valuation (T.ι (T.ρ γ f)) < 1 → w.valuation (T.ι f) < 1 := by
  obtain ⟨γ, k, l⟩ := (logLeFinrank B a).2 β a' (two_mul (p ^ T.n) ▸ add_le_add (h.le G b) (h'.le G b'))
  refine ⟨γ, k, l, fun j f c d o y => starIdentity G (logLeFinrank B a).1 b (algEquivTransApply b' g) h (h'.valuationStrictBound k fun f r => ?_) c d o (valuationIff_17.2 y)⟩
  rw [AlgEquiv.trans_apply, ← mulIdentity_26, ← mulIdentity_114 b', show β * (γ * (g⁻¹ * β)) * β⁻¹ = β * γ * g⁻¹ by group, m.fMembership_3 r _ l]
theorem valuationEqAlgebraMap_3 (G : TwoFamGenSymData m V p) (u : m.valuationInProof V w) (h : w.valuation (T.ι f) < 1) : ∃ c : AlgebraicNumbersImpl, V.valuation (c : ℂ) < 1 ∧
    T.ι (algebraMap AlgebraicNumbersImpl T.R c⁻¹ * f) ∈ w ∧ f = algebraMap AlgebraicNumbersImpl T.R c * (algebraMap AlgebraicNumbersImpl T.R c⁻¹ * f) := by
  obtain ⟨-, _, _, _, -, G⟩ := G
  obtain ⟨c, e⟩ := G.val u (T.ι f)
  refine ⟨c, (u.valuationIff_11 c).1 (e ▸ h), ?_, ?_⟩
  · rw [map_mul, show T.ι _ = _ from map_inv₀ (T.ι.comp (algebraMap AlgebraicNumbersImpl T.R)) c, inv_mul_eq_div]; exact natDegreeBound e.le
  · by_cases z : c = 0
    · simpa [z] using e
    · rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ z, map_one, one_mul]
theorem ValuationSubringValuationMemMvData.mulEqSubring (G : TwoFamGenSymData m V p) (n : ixImpl m m g⁻¹ < 2 * p ^ T.n) (b : PbImpl s g Φ) (F : ValuationSubringValuationMemMvData m V p Φ w) (h : RingExpCharProveClosedDistance m V p Φ w) :
    ProjectiveVarietiesCondition_5 m V w (m.Γ ⊓ cjImpl g m.Γ) := by
  intro γ a k
  obtain ⟨u, v, d, μ, r, h⟩ := h
  obtain ⟨i, z⟩ := valuationEqOne_41 G u
  have z' := F.valuationEqOne_12 z
  let E := T.ext (T.ρ γ).toRingEquiv
  have eι : ∀ f, E (T.ι f) = T.ι (T.ρ γ f) := isFractionRingRingEquivOfRingEquivEq _
  have k1Impl : ∀ j, ∀ f ∈ T.aevalEqU (m.Γ ⊓ cjImpl g m.Γ), T.matrixInProof_16 j f → T.ι f ∈ w →
      E (T.ι f) ∈ w ∧ (w.valuation (T.ι f) = 1 → w.valuation (E (T.ι f)) = 1) := fun j f c l o => by
    obtain ⟨t, e, e1, e2, e3Impl, e4⟩ := evalLePow_2 G inf_le_left u c o l
    have e5 := detNeAlgebraMap (wMembership_2 u (mvPowerSeries_11 a e1)) fun y => (k t e e1 e2 y).ne e3Impl
    have e6 := wMembership_2 u (mvPowerSeries_11 a e4)
    have e7Impl := k _ _ e4 (totalDegreeLeC e2 l)
    simp only [map_mul (T.ρ γ), map_mul T.ι, valuationIdentity_26 e5, valuationIdentity_26 e3Impl] at e6 e7Impl
    exact (eι f).symm ▸ ⟨yMemO e5 e6, fun y => detNeAlgebraMap (yMemO e5 e6) fun q => (e7Impl q).ne y⟩
  have k2Impl := fun l => k1Impl 1 _ (subEqZeroMatrixMembershipEq b (m.fMembership_2 l)) ((matrixInProof_237 b).2 (m.z1Impl l)) (F.mem l)
  let ξ := fun l => T.ι (Φ (m.z l)) * (T.ι (Φ (m.z i)))⁻¹
  haveI : Nonempty m.κ := ⟨i⟩
  obtain ⟨l, valuationBound⟩ := Finite.exists_max fun l => w.valuation (E (ξ l) - ξ l)
  set M := w.valuation (E (ξ l) - ξ l) with hM
  have matrixIdentity_5 : ∀ x y, x ∈ w → w.valuation y ≤ M → w.valuation (x * y) ≤ M := fun x y q t =>
    (map_mul _ x y).trans_le ((mul_le_mul' (le1Impl q) t).trans_eq (one_mul M))
  let S : Subring T.Ω :=
    { carrier := {y | y ∈ w ∧ E y ∈ w ∧ w.valuation (E y - y) ≤ M}
      mul_mem' := fun {x y} q t => ⟨mul_mem q.1 t.1, map_mul E x y ▸ mul_mem q.2.1 t.2.1, by
        rw [map_mul E, show E x * E y - x * y = E x * (E y - y) + y * (E x - x) by ring]
        exact w.valuation.map_add_le (matrixIdentity_5 _ _ q.2.1 t.2.2) (matrixIdentity_5 _ _ t.1 q.2.2)⟩
      one_mem' := ⟨one_mem _, by simp, by simp⟩
      add_mem' := fun {x y} q t => ⟨add_mem q.1 t.1, map_add E x y ▸ add_mem q.2.1 t.2.1, by
        rw [map_add E, add_sub_add_comm]; exact w.valuation.map_add_le q.2.2 t.2.2⟩
      zero_mem' := ⟨zero_mem _, by simp, by simp⟩
      neg_mem' := fun {x} q => ⟨neg_mem q.1, map_neg E x ▸ neg_mem q.2.1, by
        rw [map_neg E, ← neg_sub', Valuation.map_neg]; exact q.2.2⟩ }
  have can : ∀ D ∈ S, w.valuation D = 1 → ∀ y, E y ∈ w → y * D ∈ S → y ∈ S := fun D q t y o e => ⟨yMemO t (mul_comm y D ▸ e.1), o, by
    rw [← valuationIdentity_26 t, show D * (E y - y) = (E (y * D) - y * D) - E y * (E D - D) by rw [map_mul]; ring]
    exact w.valuation.map_sub_le e.2.2 (matrixIdentity_5 _ _ o q.2.2)⟩
  have aevalIdentityEqArithmeticAction : ∀ f ∈ m.A V ⊤, T.ι f ∈ S := fun f q => by
    have : E (T.ι f) = T.ι f := (eι f).trans (congrArg _ (m.fMembership_3 q γ a))
    exact ⟨(u ⟨f, q⟩).1, this.symm ▸ (u ⟨f, q⟩).1, by simp [this]⟩
  have i1Impl := (valuationIffCoeff.1 z').2.2
  have i2Impl : E (T.ι (Φ (m.z i)))⁻¹ ∈ w := map_inv₀ E _ ▸ (valuationIffCoeff.1 ((k2Impl i).2 z')).2.2
  have hPowBoundIdentity_24 : ∀ f ∈ m.A V ⊤, mapDomainEqDegree (T.ι.comp (Φ : T.R →+* T.R)) (T.ι (Φ (m.z i)))⁻¹ f ∈ S := m.powBoundInProof_5 (S := S.comap _)
    (fun c q => by rw [Subring.mem_comap, powIdentity_112 _ _ (matrixAlgebraMap c)]; simpa using aevalIdentityEqArithmeticAction _ (m.supportedMembership q)) fun l => by
      rw [Subring.mem_comap, powIdentity_112 _ _ (m.z1Impl l), pow_one]
      exact ⟨mul_mem (F.mem l) i1Impl, map_mul E _ _ ▸ mul_mem (k2Impl l).1 i2Impl, valuationBound l⟩
  have key : ∀ j, ∀ f ∈ T.aevalEqU (m.Γ ⊓ cjImpl g m.Γ), T.matrixInProof_16 j f → T.ι f ∈ w → T.ι f ∈ S := fun j f c t o => by
    obtain ⟨e, c, c', d1, d2, q, y⟩ := totalDegreeEqZero_2 G n r r c ((subgroupRingAut _).pow_mem (wMemSubmodule inf_le_left (m.fMembership_2 i)) j) t (matrixInProof_301 i j) rfl
    replace y := y s Φ b
    have smImpl : ∀ c : _ → m.A V ⊤, (∀ a, T.matrixInProof_16 e (c a).1) → T.ι (∑ a, Φ (c a).1 * μ a) * (T.ι (Φ (m.z i)))⁻¹ ^ e ∈ S := fun c d => by
      rw [map_sum, Finset.sum_mul]
      refine sum_mem fun a _ => ?_
      convert mul_mem (hPowBoundIdentity_24 _ (c a).2) (aevalIdentityEqArithmeticAction _ (r a).1) using 1
      rw [powIdentity_112 _ _ (d a), map_mul]; exact mul_right_comm _ _ _
    refine can _ (smImpl c d1) ?_ _ (k1Impl j f ‹_› t o).1 ?_
    · rw [map_mul, detNeAlgebraMap (valuationStrictBound_10 u v (fun i => (r i).1) c).1 fun x => q (h e c d1 x) (h e c' d2 ?_)]
      · simp [z']
      · simpa only [y, Valuation.map_neg, map_mul w.valuation, map_pow, z, one_pow, one_mul] using qNeAeval o x
    · rw [← mul_assoc, y, neg_mul, mul_assoc]; exact neg_mem (mul_mem (aevalIdentityEqArithmeticAction _ (pow_mem (m.lamMembership V i) j)) (smImpl c' d2))
  obtain ⟨c, c1, c2, c3Impl⟩ := valuationEqAlgebraMap_3 G u (F.fr l i)
  have y := (mul_mem (key _ _ ((subgroupRingAut _).mul_mem ((subgroupRingAut _).algebraMap_mem _) (matrixMembership_20 b l i).2) (matrixAlgebraMap_4 _ (matrixMembership_20 b l i).1) c2)
    (can _ (key 1 _ (subEqZeroMatrixMembershipEq b (m.fMembership_2 i)) ((matrixInProof_237 b).2 (m.z1Impl i)) (F.mem i)) z' _ i2Impl (by
      rw [inv_mul_cancel₀ (valuationIffCoeff.1 z').1]; exact one_mem _))).2.2
  set Y := T.ι (algebraMap AlgebraicNumbersImpl T.R c⁻¹ * continuousAtGt p Φ l i) * (T.ι (Φ (m.z i)))⁻¹ with hY
  have e : T.ι (m.z i ^ p) * ξ l = T.ι (algebraMap AlgebraicNumbersImpl T.R c) * Y + T.ι (m.z l ^ p) := by
    have := (valuationIffCoeff.1 z').1
    rw [hY, ← mul_assoc (T.ι _) (T.ι _), ← mul_assoc (T.ι _) (T.ι _), ← map_mul T.ι (algebraMap _ _ c), ← c3Impl]
    simp only [map_sub, map_mul]; field_simp; ring
  have e' := congrArg E e
  simp only [map_mul E, map_add E, eι, AlgEquiv.commutes, m.fMembership_3 (pow_mem (m.lamMembership (K := ⊤) V _) p) γ a] at e'
  have M0 : M = 0 := by_contra fun q => lt_irrefl M (by
    conv_lhs => rw [hM, ← valuationIdentity_26 (x := T.ι (m.z i ^ p)) (by simp [z]), mul_sub, e', e, add_sub_add_right_eq_sub, ← mul_sub, map_mul]
    exact (mul_le_mul' le_rfl y).trans_lt (mul_lt_of_lt_one_left (zero_lt_iff.2 q) ((u.valuationIff_11 c).2 c1)))
  obtain ⟨hp, _, _, _, -, G⟩ := G
  obtain ⟨x, -⟩ := G.aevalIdentity_3
  refine m.valuationBoundTransEq (x := x) (subringMembership_14 g) inf_le_left a fun f q => .trans (congrArg _ (.symm ?_)) (T.algebraicNumbersIdentity γ f x)
  obtain ⟨e, t⟩ := G.powMembership_10 hp q
  refine mul_left_cancel₀ (pow_ne_zero e (Nat.cast_ne_zero.2 hp.ne_zero)) (.trans (by simp) (?_ : T.ρ γ (p ^ e * f) = _))
  rw [fEqRange ((p : T.R) ^ e * f), map_sum]
  refine Finset.sum_congr rfl fun k _ => injectiveInProof_4 ((eι _).symm.trans (sub_eq_zero.1 (w.valuation.zero_iff.1 (le_zero_iff.1 ?_))))
  exact M0 ▸ (key k _ (m.valuationBound_12.1 (AlgebraicNumbersMatrixIntermediate.gamMembership t k)).1 (matrixGam _ k) (wMembership_2 u (AlgebraicNumbersMatrixIntermediate.gamMembership t k))).2.2

end PureShimura.FrobeniusCongruences
