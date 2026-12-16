import P.EffectiveAbelianVarieties.RationalPeriodLattices.Submodule
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.AevalIff
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.SubmoduleLePow

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K ChartsAndUniformization Matrix Filter

variable {g : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} {F : V (Fin g) → ℂ} {a a' l t : ZmultiplesCarrier (Fin g)} {n : ℕ}

abbrev SubmoduleCarrier_2 (g : ℕ) : Type := ZmultiplesCarrier (Fin g) ⧸ submoduleInProof_19 (Fin g)

def NullCondition (σ : RingAut ℂ) (u : AddMonoid.End (SubmoduleCarrier_2 g)) (F F' : V (Fin g) → ℂ) : Prop :=
  ∀ n ≠ 0, ∀ a a', n • a ∈ submoduleInProof_19 _ → MatrixAlgCondition u (2 * n) a a' → σ (F (existsEncArr a)) = F' (existsEncArr a')

def SubmoduleCondition_60 (σ : RingAut ℂ) (u : AddMonoid.End (SubmoduleCarrier_2 g)) : Prop :=
  ∀ n ≠ 0, ∀ a a' b b', n • a ∈ submoduleInProof_19 _ → n • b ∈ submoduleInProof_19 _ → MatrixAlgCondition u (2 * n) a a' → MatrixAlgCondition u (2 * n) b b' →
    σ (ex (subIsSymm a b : ℚ)) = ex (subIsSymm a' b' : ℚ)

theorem MatrixAlgCondition.targetNonneg {u : AddMonoid.End (SubmoduleCarrier_2 g)} {m : ℕ} (h : MatrixAlgCondition u m a a') (m₀ : m ≠ 0)
    (ha : n • a ∈ submoduleInProof_19 _) : n • a' ∈ submoduleInProof_19 _ := by
  have k : ∀ x : ZmultiplesCarrier (Fin g), (n * m) • (((m : ℚ)⁻¹ • x : ZmultiplesCarrier (Fin g)) : SubmoduleCarrier_2 g) = (n • x : ZmultiplesCarrier (Fin g)) := fun x => by
    rw [← QuotientAddGroup.mk_nsmul, mul_smul, ← Nat.cast_smul_eq_nsmul ℚ m, smul_inv_smul₀ (Nat.cast_ne_zero.2 m₀)]
  rw [← QuotientAddGroup.eq_zero_iff, ← k, ← show _ = _ from h, ← map_nsmul, k,
    (QuotientAddGroup.eq_zero_iff _).2 ha, map_zero]

theorem existsQuotientAddGroupMkSurjective (u : AddMonoid.End (SubmoduleCarrier_2 g)) (n₀ : n ≠ 0) (a : ZmultiplesCarrier (Fin g)) : ∃ a', MatrixAlgCondition u n a a' := by
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (u ((n : ℚ)⁻¹ • a : ZmultiplesCarrier (Fin g)))
  exact ⟨(n : ℚ) • x, by rw [MatrixAlgCondition, inv_smul_smul₀ (Nat.cast_ne_zero.2 n₀), hx]⟩

private theorem symIdentity_67 (a b : ZmultiplesCarrier (Fin g)) : ((sym (existsEncArr a) (existsEncArr b) : ℝ) : ℂ) = (subIsSymm a b : ℚ) := by
  simp [sym, subIsSymm, existsEncArr, dotProduct]

private theorem deepEq (a : ZmultiplesCarrier (Fin g)) : ((2 : ℕ) : ℝ) • existsEncArr a = existsEncArr (2 • a) := by
  ext <;> simp [existsEncArr]

private theorem mulIdentity_729 (c d : ℕ) (a b : ZmultiplesCarrier (Fin g)) : subIsSymm (c • a) (d • b) = c * d * subIsSymm a b := by
  simp only [subIsSymm, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul]
  ring

private theorem dotProductCommEq_10 (a b : ZmultiplesCarrier (Fin g)) : subIsSymm a b = -subIsSymm b a := by
  simp [subIsSymm, dotProduct_comm]

private theorem castAddMulOneEq_2 {x y : ℚ} (z : ℤ) (h : x = y + 2 * z) : ex x = ex y := by
  rw [h, Rat.cast_add, addEqMul_2, show ((2 * z : ℚ) : ℂ) = 2 * z by push_cast; rfl, mulEqOne_10, mul_one]

private theorem addIdentity_1140 (a b : ZmultiplesCarrier (Fin g)) (F : V (Fin g) → ℂ) :
    algebraicIndependentEqZero 1 (existsEncArr a) (algebraicIndependentEqZero 1 (existsEncArr b) F) = ex (subIsSymm b a : ℚ) • algebraicIndependentEqZero 1 (existsEncArr (a + b)) F := by
  rw [symIdentity_6, subgroupInProof_3.addIdentity_71, symIdentity_67, Complex.ofReal_one, one_mul]

private theorem fIdentity_36 (h : subgroupInProof_3.mvPowerSeries_2 Ω (submoduleInProof_19 _) F) (hl : l ∈ submoduleInProof_19 _) : algebraicIndependentEqZero 1 (existsEncArr (2 • l)) F = F := by
  obtain ⟨ε, e, k⟩ := h.2 l hl
  have : algebraicIndependentEqZero 1 (existsEncArr l) (ε • F) = ε • algebraicIndependentEqZero 1 (existsEncArr l) F := funext fun _ => mul_left_comm _ _ _
  have z : subIsSymm l l = 0 := by linarith [dotProductCommEq_10 l l]
  rw [two_nsmul, ← one_smul ℂ (algebraicIndependentEqZero _ _ _), ← oneIdentity_14, ← Rat.cast_zero, ← z, ← addIdentity_1140, k, this, k, smul_smul, ← sq,
    e, one_smul]

private theorem powGt_55 (mvPowerSeriesPderiv : subringMvPolynomial Ω) (h : subgroupInProof_3.mvPowerSeries_2 Ω (submoduleInProof_19 _) F) (ht : 2 • t ∈ submoduleInProof_19 _) :
    ActionCondition Ω (submoduleInProof_19 _) (2 ^ 2) fun x => algebraicIndependentEqZero 1 (existsEncArr t) F (((2 : ℕ) : ℝ) • x) := by
  refine ⟨?_, fun l hl => funext fun x => ?_⟩
  · obtain ⟨f, d, hf⟩ := h.1.algebraicIndependentEqZero mvPowerSeriesPderiv (existsEncArr t)
    refine ⟨fun z => f ((2 : ℂ) • z), by fun_prop, fun x => ?_⟩
    have c : ∀ y : Fin g → ℝ, ofRealIdentity (((2 : ℕ) : ℝ) • y) = (2 : ℂ) • ofRealIdentity y := fun y => funext fun i => by simp [ofRealIdentity]
    have p : mapsToIdentity Ω (((2 : ℕ) : ℝ) • x) = (2 : ℂ) • mapsToIdentity Ω x := by
      rw [mapsToIdentity, mapsToIdentity, Prod.smul_fst, Prod.smul_snd, c, c, mulVec_smul, smul_add]
    beta_reduce
    rw [hf, p, Prod.smul_fst, c, smul_dotProduct, dotProduct_smul]
    congr 2
    simp only [smul_eq_mul]
    push_cast
    ring
  · obtain ⟨s, -, hs, -⟩ := PadicAlgClRingAutTheory.existsDotProduct ht hl
    have : algebraicIndependentEqZero 1 (existsEncArr (2 • l)) (algebraicIndependentEqZero 1 (existsEncArr t) F) = algebraicIndependentEqZero 1 (existsEncArr t) F := by
      conv_rhs => rw [← fIdentity_36 h hl]
      rw [addIdentity_1140, addIdentity_1140, add_comm, castAddMulOneEq_2 s]
      have a := mulIdentity_729 2 1 t l
      have b := mulIdentity_729 1 2 t l
      rw [one_smul] at a b
      rw [dotProductCommEq_10 (2 • l), ← hs, a, b]
      push_cast
      ring
    conv_rhs => rw [← this]
    rw [algebraicIndependentEqZero, algebraicIndependentEqZero, algebraicIndependentEqZero, algebraicIndependentEqZero, smul_add, deepEq]
    congr 2
    rw [← deepEq]
    simp only [sym, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    push_cast
    ring

private theorem valuedLeMultiplicative (U : ℕ → ZmultiplesCarrier (Fin g) →ₗ[ℚ] ZmultiplesCarrier (Fin g)) (hU : ∀ N, ∀ l ∈ submoduleInProof_19 _, U N l ∈ submoduleInProof_19 _) :
    ∃ u : AddMonoid.End (SubmoduleCarrier_2 g), ∀ n ≠ 0, ∀ a a', MatrixAlgCondition u n a a' →
      ∀ᶠ N in hyperfilter ℕ, ∃ l ∈ submoduleInProof_19 _, a' = U N a + n • l := by
  let W (N) : SubmoduleCarrier_2 g →+ SubmoduleCarrier_2 g := QuotientAddGroup.map _ _ (U N).toAddMonoidHom (hU N)
  choose u hu using fun y : SubmoduleCarrier_2 g => show ∃ z, ∀ᶠ N in hyperfilter ℕ, W N y = z by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨m, m₀, hm⟩ := PadicAlgClRingAutTheory.finitePlaceEqAlgebraMap a
    obtain ⟨z, -, hz⟩ := ((hyperfilter ℕ).eventually_exists_mem_iff (P := fun z N => W N a = z)
      (ThetaConstants.repEqZero.submoduleLePow_4 (g := g) m₀).1).1 (.of_forall fun N => ⟨_, show m • W N a = 0 by
        rw [← map_nsmul, ← QuotientAddGroup.mk_nsmul, (QuotientAddGroup.eq_zero_iff _).2 hm, map_zero], rfl⟩)
    exact ⟨z, hz⟩
  refine ⟨AddMonoidHom.mk' u fun x y => ?_, fun n n₀ a a' h => (hu ((n : ℚ)⁻¹ • a : ZmultiplesCarrier (Fin g))).mono fun N k => ?_⟩
  · obtain ⟨N, p, q, r⟩ := ((hu x).and ((hu y).and (hu (x + y)))).exists
    rw [← p, ← q, ← r, map_add]
  · refine ⟨_, QuotientAddGroup.eq_iff_sub_mem.1 (k.trans h).symm, ?_⟩
    change _ = _ + n • (_ - U N _)
    rw [map_smul, ← smul_sub, ← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 n₀), add_sub_cancel]

theorem lamIffDerivation (mvPowerSeriesPderiv : subringMvPolynomial Ω) (σ : RingAut ℂ) : ∃ Ω' u, subringMvPolynomial Ω' ∧ SubmoduleCondition_60 σ u ∧ ∀ t, 2 • t ∈ submoduleInProof_19 _ →
    ∃ F', ActionCondition Ω' (submoduleInProof_19 _) (2 ^ 2) F' ∧ NullCondition σ u (isOfFinOrderEqValuationIdentity Ω 2 t) F' := by
  obtain ⟨Ω', F, s, sec, k⟩ := ThetaConstants.existsIntermediateField_3 mvPowerSeriesPderiv σ
  choose U keep hU using fun N : ℕ => k N.factorial N.factorial_ne_zero
  obtain ⟨u, hu⟩ := valuedLeMultiplicative U keep
  have deep : ∀ a : ZmultiplesCarrier (Fin g), ∀ᶠ N : ℕ in hyperfilter ℕ, N.factorial • a ∈ submoduleInProof_19 _ := fun a => by
    obtain ⟨m, m₀, hm⟩ := PadicAlgClRingAutTheory.finitePlaceEqAlgebraMap a
    refine Nat.hyperfilter_le_atTop ((eventually_ge_atTop m).mono fun N h => ?_)
    obtain ⟨c, hc⟩ := Nat.dvd_factorial (Nat.pos_of_ne_zero m₀) h
    rw [hc, mul_nsmul]
    exact nsmul_mem hm c
  have int : ∀ N {n : ℕ} {a l}, n • a ∈ submoduleInProof_19 _ → l ∈ submoduleInProof_19 _ → ∃ z : ℤ, subIsSymm ((2 * n) • l) (U N a) = 2 * z := by
    intro N n a l ha hl
    obtain ⟨z, -, hz, -⟩ := PadicAlgClRingAutTheory.existsDotProduct hl (keep N _ ha)
    refine ⟨z, ?_⟩
    rw [← hz, map_nsmul, ← one_smul ℕ (U N a), mulIdentity_729, one_smul, ← one_smul ℕ l, mulIdentity_729, one_smul]
    push_cast
    ring
  refine ⟨Ω', u, s, fun n n₀ a a' b b' ha hb p q => ?_, fun t ht => ?_⟩
  · obtain ⟨N, ⟨⟨l, hl, rfl⟩, m, hm, rfl⟩, d, d'⟩ := (((hu _ (by positivity) _ _ p).and
      (hu _ (by positivity) _ _ q)).and ((deep a).and (deep b))).exists
    obtain ⟨x, hx⟩ := int N hb hl
    obtain ⟨y, hy⟩ := int N ha hm
    obtain ⟨z, -, hz, -⟩ := PadicAlgClRingAutTheory.existsDotProduct hl hm
    have w := mulIdentity_729 (2 * n) (2 * n) l m
    rw [(hU N a d).2 b d', eq_comm]
    refine castAddMulOneEq_2 (x - y + 2 * n * n * z) ?_
    rw [dotProductCommEq_10] at hy
    simp only [AddSubAssocZsmulOneTheory.smulSndEq, map_add, LinearMap.add_apply] at hx hy hz w ⊢
    push_cast at w ⊢
    rw [w, hx, hz]
    linear_combination -hy
  obtain ⟨t', p⟩ := existsQuotientAddGroupMkSurjective u (n := 2 * 2) (by decide) t
  have form := powGt_55 s sec (p.targetNonneg (by decide) ht)
  refine ⟨_, form, fun n n₀ a a' ha q => ?_⟩
  obtain ⟨N, ⟨⟨l, hl, rfl⟩, m, hm, rfl⟩, d, d', d''⟩ := (((hu _ (by decide) _ _ p).and
    (hu _ (by positivity) _ _ q)).and ((deep t).and ((deep (2 • a)).and (deep (2 • a + t))))).exists
  obtain ⟨x, hx⟩ := int N ht hl
  obtain ⟨y, hy⟩ := int N ha hm
  have shift := congrFun (form.2 _ (nsmul_mem hm (2 * n))) (existsEncArr (U N a))
  rw [algebraicIndependentEqZero, symIdentity_67, hy, show ex (((2 ^ 2 : ℕ) : ℝ) * ((2 * y : ℚ) : ℂ)) = 1 from
    (congrArg ex (by push_cast; ring)).trans (mulEqOne_10 (4 * y)), one_mul, ← subgroupInProof_3.addIdentity_71] at shift
  have move := addIdentity_1140 (U N t) ((2 * 2) • l) F
  rw [castAddMulOneEq_2 (y := 0) x (by rw [hx, zero_add]), Rat.cast_zero, oneIdentity_14, one_smul, mul_smul,
    fIdentity_36 sec (nsmul_mem hl 2), ← mul_smul] at move
  rw [shift, ← move, isOfFinOrderEqValuationIdentity, deepEq, deepEq, algebraicIndependentEqZero, algebraicIndependentEqZero, symIdentity_67, symIdentity_67, Complex.ofReal_one, one_mul, one_mul,
    ← subgroupInProof_3.addIdentity_71, ← subgroupInProof_3.addIdentity_71, map_mul, (hU N t d).2 _ d', (hU N _ d'').1, map_add, map_nsmul]

end ExplicitAbelianVarieties
