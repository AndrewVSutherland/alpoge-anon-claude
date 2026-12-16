import P.IntegralShimuraModels.HeckeFrobenius.MvPowerSeriesValuation
set_option autoImplicit false
set_option pp.maxSteps 40
noncomputable section
namespace PureShimura.HeckeFrobenius.MatrixDetCondition
open Matrix MvPowerSeries PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof PureShimura.IntegralExpansions
variable {T : subgroupInProof} {m : T.AlgebraicNumbersMatrixIntermediate} {V : ValuationSubring ℂ} {p : ℕ} {x : T.X} {I : toLexInProof m} {τ : matrixInProof_7 T}

theorem subringInProof_435 {σ : Type} {A A' B B' U U' Z Z' : MvPowerSeries σ ℂ} (a : subringInProof_21 V A) (a' : subringInProof_21 V A') (b : subringInProof_21 V B) (b' : subringInProof_21 V B')
    (u : subringInProof_21 V U) (u' : subringInProof_21 V U') (z : subringInProof_21 V Z) (z' : subringInProof_21 V Z') (h1 : subringInProof_5 V (A * B - U)) (h2 : subringInProof_5 V (A' * B' - U'))
    (h3 : subringInProof_5 V (U * B' * Z - U' * B * Z')) (h4 : ¬ subringInProof_5 V (B * B')) : subringInProof_5 V (A * Z - A' * Z') := by
  have li : ∀ {F : MvPowerSeries σ ℂ}, subringInProof_21 V F → ∃ G, MvPowerSeries.map V.subtype G = F := fun h => ⟨fun a => ⟨_, h a⟩, rfl⟩
  have smImpl : ∀ G : MvPowerSeries σ V, subringInProof_5 V (MvPowerSeries.map V.subtype G) ↔ MvPowerSeries.map (IsLocalRing.residue V) G = 0 :=
    fun G => (forall_congr' fun a => ((IsLocalRing.residue_eq_zero_iff _).trans (V.valuation_lt_one_iff _)).symm).trans
      MvPowerSeries.ext_iff.symm
  obtain ⟨⟨A, rfl⟩, ⟨A', rfl⟩, ⟨B, rfl⟩, ⟨B', rfl⟩, ⟨U, rfl⟩, ⟨U', rfl⟩, ⟨Z, rfl⟩, Z', rfl⟩ :=
    And.intro (li a) (And.intro (li a') (And.intro (li b) (And.intro (li b') (And.intro (li u) (And.intro (li u')
      (And.intro (li z) (li z')))))))
  simp only [← map_mul, ← map_sub, smImpl] at h1 h2 h3 h4 ⊢
  simp only [map_mul, map_sub] at h1 h2 h3 h4 ⊢
  refine (mul_eq_zero.1 ?_).resolve_left h4
  linear_combination MvPowerSeries.map (IsLocalRing.residue V) B' * MvPowerSeries.map (IsLocalRing.residue V) Z * h1 -
    MvPowerSeries.map (IsLocalRing.residue V) B * MvPowerSeries.map (IsLocalRing.residue V) Z' * h2 + h3
theorem injKey (inj : ValuationSubringAevalCondition) (cmp : IntermediateFieldGeneralType) : ProConditionFamCondition := by
  intro T m _ V p κ _ _ _ r _ G _ R _ x s δ Φ φ F h t I τ c aevalMemSubmodule
  have ijImpl := (inj T m V p G _).2 I τ c
  have key : ∀ L : List (Fin T.n), ∃ s' Φ', PbImpl s' (L.map δ).prod Φ' ∧ s' • (L.map δ).prod • t • x = t • x ∧
      SubringMapsCondition Φ' r r (L.map φ).prod τ := fun L => by
    induction L with
    | nil => exact ⟨1, AlgEquiv.refl, fun y f => by simp, by simp, fun a => ⟨(ijImpl a).1, fun u b e => (ijImpl (a * b - u)).2.2
        ((R.1 _).1 (by rw [map_sub, map_mul]; exact sub_eq_zero.2 e))⟩⟩
    | cons j L ih =>
      obtain ⟨s', Φ', h1, h2, h3⟩ := ih
      have fx : s j • δ j • t • x = t • x := by rw [T.mvPolynomialNeAeval, smul_comm, (F.fix.2 j).1]
      have e : ∀ y : T.X, (s' * s j) • ((j :: L).map δ).prod • y = s' • (L.map δ).prod • s j • δ j • y := fun y => by
        rw [List.map_cons, List.prod_cons, (Commute.list_prod_right _ _ (List.forall_mem_map.2 fun i _ => (F.fix.2 i).2 j)).eq,
          mul_smul, mul_smul, T.mvPolynomialNeAeval]
      exact ⟨s' * s j, Φ'.trans (Φ j), fun y f => by rw [e]; exact ((F.pf j).pb y _).trans (h1 _ f), by rw [e, fx, h2],
        cmp T m m V p κ κ r r G G R R m κ r (s j) (δ j) (Φ j) (φ j) _ I τ Φ' _ I τ (F.pf j).pb c
          ((F.pf j).reg 1 (one_mem _) 1 (one_mem _) _ _ I τ (by rw [one_mul, mul_one]; exact (F.pf j).pb) c
            (by rw [one_mul, mul_one, fx]; exact c.1)) (fx.symm ▸ c) h3⟩
  obtain ⟨s', Φ', h1, h2, h3⟩ := key (List.finRange T.n)
  rw [← List.ofFn_eq_map] at h1 h2 h3
  generalize (List.ofFn φ).prod = ψ at h h3
  have fr : ∀ a : κ, ∃ u b, r b ≠ 0 ∧ a * r b = r u := fun a => by
    obtain ⟨u, b, rfl⟩ := R.2 a
    by_cases z : r b = 0
    · exact ⟨0, 1, by simp, by simp [z]⟩
    · exact ⟨u, b, z, div_mul_cancel₀ _ z⟩
  refine ⟨s', Φ', ⟨c, aevalMemSubmodule⟩, ⟨h1, h2⟩, fun i => ⟨(h3 (onePointSubfield m V i)).1, fun j => ?_⟩⟩
  obtain ⟨u, b, b0Impl, e⟩ := fr (ψ (r (onePointSubfield m V i)))
  obtain ⟨u', b', hValuePos_42, e'⟩ := fr (ψ (r (onePointSubfield m V j)))
  have id : ψ (r (onePointSubfield m V i)) * r (onePointSubfield m V j) ^ p = r (onePointSubfield m V i) ^ p * ψ (r (onePointSubfield m V j)) := by
    by_cases z : r (onePointSubfield m V j) = 0
    · rw [z, map_zero, zero_pow G.1.ne_zero, mul_zero, mul_zero]
    · rw [← div_eq_div_iff ((map_ne_zero ψ).2 z) (pow_ne_zero p z), ← map_div₀, h, div_pow]
  have k1Impl := (h3 _).2 _ _ e
  have k2Impl := (h3 _).2 _ _ e'
  have k3 : subringInProof_5 V (τ (u.1 * b'.1 * m.z j ^ p - u'.1 * b.1 * m.z i ^ p)) :=
    (ijImpl (u * b' * onePointSubfield m V j ^ p - u' * b * onePointSubfield m V i ^ p)).2.2 ((R.1 _).1 (by
      simp only [map_sub, map_mul, map_pow, ← e, ← e']; linear_combination r b * r b' * id))
  have k4 : ¬ subringInProof_5 V (τ (b.1 * b'.1)) := fun z => mul_ne_zero b0Impl hValuePos_42 ((map_mul r b b').symm.trans ((R.1 _).2 ((ijImpl (b * b')).2.1 z)))
  simp only [map_sub, map_mul] at k1Impl k2Impl k3 k4 ⊢
  exact subringInProof_435 (h3 (onePointSubfield m V i)).1 (h3 (onePointSubfield m V j)).1 (ijImpl b).1 (ijImpl b').1 (ijImpl u).1 (ijImpl u').1 (ijImpl (onePointSubfield m V j ^ p)).1 (ijImpl (onePointSubfield m V i ^ p)).1 k1Impl k2Impl k3 k4

end PureShimura.HeckeFrobenius.MatrixDetCondition
