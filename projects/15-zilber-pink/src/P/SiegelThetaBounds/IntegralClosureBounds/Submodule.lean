import P.SiegelThetaBounds.IntegralClosureBounds.XDvdSubCOver

set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties.IntegralClosureBounds
open Polynomial

variable {L : Type} [Field L] [CharZero L] {n : ℕ} {T : Fin (n + 1) → L} {O : ValuationSubring L}

theorem valuationEqOne_69 {V : ValuationSubring L} {w : L} (h0 : w ≠ 0) (h : w ∈ V) (h' : w⁻¹ ∈ V) : V.valuation w = 1 :=
  ((V.valuation_le_one_iff _).2 h).eq_or_lt.resolve_right fun l =>
    (V.mem_nonunits_iff_or.1 (V.mem_nonunits_iff.2 l)).elim h0 fun e => e h'

theorem valuationLePow_8 {σ : Type} {x : σ → L} {V : ValuationSubring L} {γ : V.ValueGroup} (hγ : 1 ≤ γ)
    (h : ∀ i, V.valuation (x i) ≤ γ) {J : MvPolynomial σ ℤ} {C : ℕ} (hJImpl : J.totalDegree ≤ C) :
    V.valuation (mvPolynomialInProof_8 x J) ≤ γ ^ C := by
  conv_lhs => rw [J.as_sum, map_sum]
  refine V.valuation.map_sum_le fun μ hμ => ?_
  rw [aevalIdentity_32, MvPolynomial.aeval_monomial, map_mul, Finsupp.prod, map_prod]
  refine (mul_le_of_le_one_left' (oneBound_70 _ _)).trans ((Finset.prod_le_prod' (g := fun i => γ ^ μ i) fun i _ => by
    rw [map_pow]; exact pow_le_pow_left' (h i) _).trans ?_)
  rw [Finset.prod_pow_eq_pow_sum]
  exact pow_le_pow_right₀ hγ ((MvPolynomial.le_totalDegree hμ).trans hJImpl)

def submoduleInProof_158 (T : Fin (n + 1) → L) (w a : L) : Prop :=
  ∀ V : ValuationSubring L, (∀ i, T i ∈ V) → (∀ q : ℚ, (q : L) ∈ V) → w⁻¹ ∈ V → a ∈ V

variable (δ : Derivation ℤ L L)

theorem mvPolynomialMemV_3 {V : ValuationSubring L} (h1 : ∀ i, T i ∈ V) (h2 : ∀ q : ℚ, (q : L) ∈ V) (h3 : ∀ i, δ (T i) ∈ V)
    (x : MvPolynomial (Fin (n + 1)) ℚ) : δ (mvPolynomialInProof_87 T x) ∈ V := by
  induction x using MvPolynomial.induction_on with
  | C a => simp [valueEqZero_501]
  | add p q hp hq => rw [map_add, map_add]; exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, δ.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem (mvPolynomialMemA V h1 h2 p) (by simpa using h3 i)) (mul_mem (mvPolynomialMemA V h1 h2 _) hp)

variable [IsAlgClosed L] [Algebra.IsAlgebraic (submoduleMatrix_5 T) L]

theorem submoduleInProof_158.subgroupEquiv_2 {w a : L} (hw : w ∈ submoduleMatrix_5 T) (h : submoduleInProof_158 T w a) (g : L ≃ₐ[submoduleMatrix_5 T] L) : submoduleInProof_158 T w (g a) := fun V h1 h2 h3 =>
  ValuationSubring.mem_comap.1 (h (V.comap (g : L →+* L)) (fun i => aMemComap g (intermediateFieldSubsetAdjoinMem T i) (h1 i))
    (fun q => aMemComap g (SubfieldClass.ratCast_mem _ q) (h2 q)) (aMemComap g (inv_mem hw) h3))

theorem aevalIff_37 {K : Type} [Field K] [CharZero K] [Algebra K L] [Algebra.IsAlgebraic K L] (b : L) :
    ∃ s : Multiset L, aeval b (derivative (minpoly K b)) = (s.map (b - ·)).prod ∧
      ∀ x, x ∈ s ↔ x ≠ b ∧ ∃ g : L ≃ₐ[K] L, g b = x := by
  classical
  have := normalInProof (K := K) (L := L)
  have hi : IsIntegral K b := Algebra.IsIntegral.isIntegral b
  have hm := (minpoly.monic hi).map (algebraMap K L)
  have hr : ∀ x, x ∈ ((minpoly K b).map (algebraMap K L)).roots ↔ ∃ g : L ≃ₐ[K] L, g b = x := fun x => by
    rw [mem_roots hm.ne_zero, IsRoot, eval_map_algebraMap]
    exact ⟨minpoly.exists_algEquiv_of_root' hi.isAlgebraic, by
      rintro ⟨g, rfl⟩; rw [aeval_algHom_apply, minpoly.aeval, map_zero]⟩
  have e := (IsAlgClosed.splits _).eval_root_derivative hm ((hr b).2 ⟨1, rfl⟩)
  rw [derivative_map, eval_map_algebraMap] at e
  exact ⟨_, e, fun x => by
    rw [(nodup_roots (Separable.map (Algebra.IsSeparable.isSeparable K b))).mem_erase_iff, hr]⟩

theorem submoduleInProof_158.aevalEqPolynomial (hT : AlgebraicIndependent ℚ T) (hδ : ∀ i, δ (T i) ∈ subringInProof_15 T) {W : MvPolynomial (Fin (n + 1)) ℚ}
    (hW : W ≠ 0) {intermediateFieldInProof_13 : IntermediateField (submoduleMatrix_5 T) L} [FiniteDimensional (submoduleMatrix_5 T) intermediateFieldInProof_13] (hS : SubmoduleLiftCondition T intermediateFieldInProof_13 (mvPolynomialInProof_87 T W))
    (a : intermediateFieldInProof_13) (ha : submoduleInProof_158 T (mvPolynomialInProof_87 T W) a) : submoduleInProof_158 T (mvPolynomialInProof_87 T W) (δ a) := by
  classical
  intro V h1 h2 h3
  have hF := mvPolynomialInProof_379 (y := T) hT fun _ => .inl rfl
  have hw : mvPolynomialInProof_87 T W ∈ submoduleMatrix_5 T := mvPolynomialMemA _ (intermediateFieldSubsetAdjoinMem T) (SubfieldClass.ratCast_mem _) W
  have u := valuationEqOne_69 (hF.evalIffFilter hW) (mvPolynomialMemA V h1 h2 W) h3
  have disjointCen := mvPolynomialMemV_3 δ h1 h2 fun i => aMemO.1 (hδ i) V h1
  have addSubmonoidInProof_2 : ∀ c : submoduleMatrix_5 T, submoduleInProof_158 T (mvPolynomialInProof_87 T W) c → δ c ∈ V := fun c hc => by
    obtain ⟨m, hm⟩ := hF.clear isUnitMvPolynomial_2 (a := (c : L)) hW fun π hπ d => by
      obtain ⟨V', hV⟩ := subringCarrier _ L _ π hF.inj hπ
      refine ⟨V', hV, fun g => hc.subgroupEquiv_2 hw g V' (fun i => by simpa using (hV (MvPolynomial.X i)).1)
        (fun q => by simpa using (hV (MvPolynomial.C q)).1) ?_⟩
      rw [← V'.valuation_le_one_iff, map_inv₀, hV.mvPolynomialIdentity d, inv_one]
    obtain ⟨x, hx⟩ := hF.algebraMapIdentity_33 (b := ⟨_, mul_mem (pow_mem hw m) c.2⟩) hm
    change _ = mvPolynomialInProof_87 T W ^ m * (c : L) at hx
    have := sub_mem (disjointCen x) (mul_mem (hc V h1 h2 h3) (disjointCen (W ^ m)))
    rw [hx, δ.leibniz, map_pow (mvPolynomialInProof_87 T), smul_eq_mul, smul_eq_mul, add_sub_cancel_right] at this
    exact rMemOnePoint (by rw [map_pow, u, one_pow]) this
  have key : ∀ b : intermediateFieldInProof_13, submoduleInProof_158 T (mvPolynomialInProof_87 T W) b → (∀ ι ∈ Finset.univ.erase intermediateFieldInProof_13.val, V.valuation (b - ι b) = 1) → δ b ∈ V := by
    intro b hb hs
    obtain ⟨s, e, hs'⟩ := aevalIff_37 (K := submoduleMatrix_5 T) (b : L)
    have u' : V.valuation (aeval (b : L) (derivative (minpoly (submoduleMatrix_5 T) (b : L)))) = 1 := by
      rw [e, map_multiset_prod, Multiset.map_map]
      refine Multiset.prod_eq_one fun x hx => ?_
      obtain ⟨ρ, hρ, rfl⟩ := Multiset.mem_map.1 hx
      obtain ⟨ne, g, rfl⟩ := (hs' ρ).1 hρ
      exact hs (submoduleInProof_2 intermediateFieldInProof_13 g) (Finset.mem_erase.2 ⟨fun e => ne (AlgHom.congr_fun e b), Finset.mem_univ _⟩)
    rw [← V.valuation_le_one_iff, minpolyIdentity_2 (K := submoduleMatrix_5 T) δ, map_div₀, u', div_one, Valuation.map_neg]
    exact sumLeOne_4 _ (fun c => δ (algebraMap (submoduleMatrix_5 T) L c)) ((V.valuation_le_one_iff _).2 (hb V h1 h2 h3)) fun i =>
      (V.valuation_le_one_iff _).2 (addSubmonoidInProof_2 _ fun V' a1 a2 a3 => rangeNonneg V'.toSubring (fun g => hb.subgroupEquiv_2 hw g V' a1 a2 a3) i)
  have cl : ∀ (x y : intermediateFieldInProof_13) (m : ℕ), submoduleInProof_158 T (mvPolynomialInProof_87 T W) x → submoduleInProof_158 T (mvPolynomialInProof_87 T W) y → submoduleInProof_158 T (mvPolynomialInProof_87 T W) (x - m * y : intermediateFieldInProof_13) :=
    fun x y m hx hy V' a1 a2 a3 => by
      simpa using sub_mem (hx V' a1 a2 a3) (mul_mem (natCast_mem V' m) (hy V' a1 a2 a3))
  obtain ⟨y, hy, y1Impl, y2⟩ := gramEqDet (v := V.valuation) (fun m hm => valuationEqOne_69 (Nat.cast_ne_zero.2 hm) (natCast_mem V m)
      (by simpa using h2 (m : ℚ)⁻¹)) (fun x : intermediateFieldInProof_13 => submoduleInProof_158 T (mvPolynomialInProof_87 T W) x) (fun V' _ _ _ => zero_mem V') cl
    (fun (ι : intermediateFieldInProof_13 →ₐ[submoduleMatrix_5 T] L) x => x - ι x) (fun ι x y m => by simp; ring) (fun ι x hx => by
      obtain ⟨g, hg⟩ := existsHaveINormal intermediateFieldInProof_13 ι
      exact (V.valuation_le_one_iff _).2 (sub_mem (hx V h1 h2 h3) (hg x ▸ hx.subgroupEquiv_2 hw g V h1 h2 h3)))
    (Finset.univ.erase intermediateFieldInProof_13.val) fun ι hι => by
      obtain ⟨b, b1Impl, b2Impl⟩ := hS V h1 h2 u intermediateFieldInProof_13.val ι (Finset.ne_of_mem_erase hι).symm
      exact ⟨b, fun V' a1 a2 _ => aMemO_2.1 b1Impl V' a1 a2, b2Impl⟩
  obtain ⟨m, hm⟩ := y2 a ha
  have := add_mem (key _ (cl a y m ha hy) hm) (mul_mem (natCast_mem V m) (key y hy y1Impl))
  simpa using this

theorem Over.valuationLtOne_5 (hT : AlgebraicIndependent ℚ T) (hO : Over (mvPolynomialInProof_8 T) (MvPolynomial.X 0) O) (d0 : δ (T 0) = T 0)
    (d1 : ∀ i, i ≠ 0 → δ (T i) = 0) : (∀ b : submoduleMatrix_5 T, ∃ c, δ (algebraMap (submoduleMatrix_5 T) L b) = algebraMap (submoduleMatrix_5 T) L c) ∧
      (∀ a, O.valuation (δ a) ≤ O.valuation a) ∧ ∀ a, O.valuation a ≤ 1 → O.valuation (δ a) < 1 := by
  have h := hO.residueIdentity hT
  have hκ := subfieldClosureSubfield (algebraicIndependentMatrix hT)
  have hF := h.mvPolynomialEqEval hκ h.lt (intermediateFieldSubsetAdjoinMem T 0) (c := 1) (by simp)
  have hX := h.over hκ h.lt
  have disjointCen := derivativeIdentity_10 δ (fun x => valueEqZero_468 δ d1 (hκ.k x)) d0
  have hL := (valuationInProof_10 hT hO).valuationLtOne_5 δ (hX.valuationBound_8 hF prime_X δ (fun x => disjointCen x ▸ (hX _).1) (by rw [sIdentity_44, d0]))
  exact ⟨hF.aevalEqPolynomial δ fun x => ⟨_, disjointCen x⟩, hL, fun a => oneStrictBound_28 δ (valuationInProof_10 hT hO).nat hL
    (hX.valuationLtOne_80 hF prime_X δ fun x => disjointCen x ▸ (hX _).2.2 (dvd_mul_right _ _))⟩

theorem minpolyLeFinrank {K L : Type} [Field K] [Field L] [Algebra K L] {E : IntermediateField K L} [FiniteDimensional K E]
    {a : L} (ha : a ∈ E) : (minpoly K a).natDegree ≤ Module.finrank K E := by
  have := minpoly.natDegree_le (A := K) (⟨a, ha⟩ : E)
  rwa [IntermediateField.minpoly_eq] at this

omit [IsAlgClosed L] [Algebra.IsAlgebraic (submoduleMatrix_5 T) L] in
theorem finrankPos {intermediateFieldInProof_13 : IntermediateField (submoduleMatrix_5 T) L} [FiniteDimensional (submoduleMatrix_5 T) intermediateFieldInProof_13] {a : L} (ha : a ∈ intermediateFieldInProof_13) :
    asIdealEqP T a ≤ Module.finrank (submoduleMatrix_5 T) intermediateFieldInProof_13 := minpolyLeFinrank ha

theorem valuationEqMatrix (ext : PtsMatrixCondition) (refl : CharZeroAlgebraicIndependent_3) (h4 : CharZeroIsAlgClosedCondition_2) (h6Impl : CharZeroIsAlgClosedCondition_6) (hT : IsTranscendenceBasis ℚ T) (d0 : δ (T 0) = T 0)
    (d1 : ∀ i, i ≠ 0 → δ (T i) = 0) {intermediateFieldInProof_13 : IntermediateField (submoduleMatrix_5 T) L} [FiniteDimensional (submoduleMatrix_5 T) intermediateFieldInProof_13] {N C : ℕ}
    (hN : Module.finrank (submoduleMatrix_5 T) intermediateFieldInProof_13 = N) {J : MvPolynomial (Fin (n + 1)) ℤ} (hJImpl : ¬ MvPolynomial.X 0 ∣ J)
    (hC : J.totalDegree ≤ C) (hS : SubmoduleLiftCondition T intermediateFieldInProof_13 (T 0 * mvPolynomialInProof_8 T J)) (hO : Over (mvPolynomialInProof_8 T) (MvPolynomial.X 0) O)
    {B : Finset (intermediateFieldInProof_13 →ₐ[submoduleMatrix_5 T] L)} (hB : IsSaturatedImpl O B) (g : (intermediateFieldInProof_13 →ₐ[submoduleMatrix_5 T] L) → L ≃ₐ[submoduleMatrix_5 T] L) (hg : ∀ ι (a : intermediateFieldInProof_13), g ι a = ι a)
    (Δ : MvPolynomial (Fin (n + 1)) ℤ) {f : L} (submoduleZMod_8 : f ∈ intermediateFieldInProof_13) {D D₁ e k : ℕ} {B₀ B₁ : ℝ} (b0Impl : 1 ≤ B₀) (b1Impl : 1 ≤ B₁)
    (hf : HsImpl T f D B₀) (hΔ : HsImpl T (T 0 ^ e * mvPolynomialInProof_8 T Δ * DDImpl δ (submoduleRatFunc N k) f) D₁ B₁) :
    ∃ (c : L) (G : MvPolynomial (Fin n) ℚ) (F : MvPolynomial (Fin n) ℤ),
      O.valuation (∑ ι ∈ B, g ι (DDImpl δ (submoduleRatFunc N k) f) / T 0 ^ k - c) < 1 ∧ (∀ i, G.degreeOf i ≤ D + (C + 1) * k) ∧
      mvPolynomialInProof_87 (matrixInProof_43 T) G = mvPolynomialInProof_8 (matrixInProof_43 T) (mvPolynomialInProof n J) ^ k * c ∧ submoduleInProof_10 F D₁ (N * (N * (2 * B₁) ^ N)) ∧
      mvPolynomialInProof_8 (matrixInProof_43 T) F = mvPolynomialInProof_8 (matrixInProof_43 T) (mvPolynomialInProof n Δ) * c := by
  classical
  have h := hO.residueIdentity hT.1
  have d := valuationInProof_10 hT.1 hO
  have hy := algebraicIndependentMatrix hT.1
  have hκ := subfieldClosureSubfield hy
  obtain ⟨hK, hL, hL'⟩ := hO.valuationLtOne_5 δ hT.1 d0 d1
  have st : ∀ a (e m : ℕ), a ∈ intermediateFieldInProof_13 → e * δ a - m * a ∈ intermediateFieldInProof_13 := fun a e m ha =>
    sub_mem (mul_mem (natCast_mem _ e) (supportedMembership_2 δ hK intermediateFieldInProof_13 ha)) (mul_mem (natCast_mem _ m) ha)
  have toAffinePoint_51 : ∀ i, T i ∈ intermediateFieldInProof_13 := fun i => intermediateFieldInProof_13.algebraMap_mem ⟨T i, intermediateFieldSubsetAdjoinMem T i⟩
  set x := DDImpl δ (submoduleRatFunc N k) f with hx
  have algebraMapRatFunc : x ∈ intermediateFieldInProof_13 := inductionOnEmpty_4 δ _ st _ submoduleZMod_8
  have hXMemValuationSubring : ∀ g : L ≃ₐ[submoduleMatrix_5 T] L, O.valuation (g x) ≤ O.valuation (T 0) ^ k := fun g => by
    rw [hx, ← inductionOnEmptyEq δ g (minpolyIdentityMinpolyEq δ hK g)]
    refine d.optionEquivLeftEqAeval_3 δ d0 hL hL' (fun a => ∃ b ∈ intermediateFieldInProof_13, a = g b) ?_ ?_ k ⟨f, submoduleZMod_8, rfl⟩
      ((O.valuation_le_one_iff _).2 (hO.subringInProof_15 (hf.subgroupEquiv_2 g).1))
    · rintro _ e m ⟨b, hb, rfl⟩
      exact ⟨_, st b e m hb, by simp only [minpolyIdentityMinpolyEq δ hK g, map_sub, map_mul, map_natCast]⟩
    · rintro _ ⟨b, hb, rfl⟩
      rw [minpoly.algEquiv_eq, ← hN]; exact finrankPos hb
  have mvPolynomialInProof_10 : ∀ g : L ≃ₐ[submoduleMatrix_5 T] L, g (x / T 0 ^ k) = g x / T 0 ^ k := fun g => by rw [map_div₀, map_pow, commutesSubgroupEquivEq]
  have zMemO_2 : ∀ g : L ≃ₐ[submoduleMatrix_5 T] L, g x / T 0 ^ k ∈ O := fun g => by
    rw [← O.valuation_le_one_iff, map_div₀, map_pow]; exact div_le_one_of_le₀ (hXMemValuationSubring g) zero_le
  set A := ∑ ι ∈ B, g ι x / T 0 ^ k with hA
  have IdealMvPolynomialCondition_12 : A ∈ O := sum_mem fun ι _ => zMemO_2 _
  obtain ⟨c, hc, l⟩ : ∃ c ∈ submoduleMatrix_5 (matrixInProof_43 T), O.valuation (A - c) < 1 := by
    obtain ⟨b, hb⟩ := d.totalDegreeEqAeval hB 1 ⟨_, div_mem algebraMapRatFunc (pow_mem (toAffinePoint_51 0) k)⟩ fun σ => by rw [← hg, mvPolynomialInProof_10]; exact zMemO_2 _
    simp only [← hg, mvPolynomialInProof_10, pow_one] at hb
    have hb' : O.valuation (A - b) < 1 := hb.trans_lt d.lt
    obtain ⟨c, hc, l⟩ := h.valuationLtOne_95 hκ b (by simpa using sub_mem IdealMvPolynomialCondition_12 ((O.valuation_le_one_iff _).1 hb'.le))
    exact ⟨c, hc, by simpa using O.valuation.map_add_lt hb' l⟩
  have J0Impl : J ≠ 0 := by rintro rfl; exact hJImpl (dvd_zero _)
  have jJ : mvPolynomialInProof_8 T J ≠ 0 := (subfieldClosureSubfield hT.1).evalIffFilter J0Impl
  have FCondition : mvPolynomialInProof_8 T J ∈ submoduleMatrix_5 T := aevalMemAdjoin _ (intermediateFieldSubsetAdjoinMem T) J
  have equivPerm : submoduleInProof_158 T (T 0 * mvPolynomialInProof_8 T J) x := by
    have e : T 0 * mvPolynomialInProof_8 T J = mvPolynomialInProof_87 T (MvPolynomial.map (algebraMap ℤ ℚ) (MvPolynomial.X 0 * J)) := by
      rw [mvPolynomialIdentity_57, MvPolynomial.aeval_map_algebraMap, map_mul, MvPolynomial.aeval_X, aevalIdentity_32]
    have submoduleInProof_24 : MvPolynomial.map (algebraMap ℤ ℚ) (MvPolynomial.X 0 * J) ≠ 0 := fun e' =>
      mul_ne_zero h.ne jJ (by rw [e, e', map_zero])
    rw [e] at hS ⊢
    refine (inductionOnEmpty_4 δ (fun a => a ∈ intermediateFieldInProof_13 ∧ submoduleInProof_158 T _ a) (fun a e m ha => ⟨st a e m ha.1, fun V a1 a2 a3 => ?_⟩) _
      ⟨submoduleZMod_8, fun V a1 _ _ => aMemO.1 hf.1 V a1⟩).2
    refine sub_mem (mul_mem (natCast_mem _ e) (submoduleInProof_158.aevalEqPolynomial δ hT.1 (fun i => ?_) submoduleInProof_24 hS ⟨a, ha.1⟩ ha.2 V a1 a2 a3))
      (mul_mem (natCast_mem _ m) (ha.2 V a1 a2 a3))
    by_cases hi : i = 0
    · rw [hi, d0]; exact subringMembership_6 T 0
    · rw [d1 i hi]; exact zero_mem _
  have j0Impl := hκ.evalIffFilter (mvPolynomialNeZero_15 hJImpl)
  have IsCMConditionUniformBoundsCondition : ∀ V : ValuationSubring L, (∀ x, mvPolynomialInProof_87 (matrixInProof_43 T) x ∈ V) → T 0 ∈ V → ∀ i, T i ∈ V := fun V a1 a2 =>
    Fin.cases a2 fun i => by simpa using a1 (MvPolynomial.X i)
  obtain ⟨G, hG⟩ := h.valuationEqOne_2 δ (mvPolynomialInProof_379 (y := matrixInProof_43 T) hy fun _ => .inl rfl) isUnitMvPolynomial_2 d0 d1 FCondition (hκ.k _) j0Impl (hO.isLocalRingIffValuation J)
    (fun V a1 a2 => aevalMemAdjoin V (IsCMConditionUniformBoundsCondition V a1 a2) J) (fun V a1 a2 => aMemO.1 hf.1 V (IsCMConditionUniformBoundsCondition V a1 a2)) (submoduleRatFunc N k) k
    (fun V a1 a2 a3 => equivPerm V (IsCMConditionUniformBoundsCondition V a1 a2) (fun q => by simpa using a1 (MvPolynomial.C q)) a3) hXMemValuationSubring B g hc l
  obtain ⟨r1, r2⟩ := refl _ L (matrixInProof_43 T) hy
  set p := ∏ i, (matrixInProof_43 T i)⁻¹ with hp
  have mulIdentity_5 : p ∈ submoduleMatrix_5 (matrixInProof_43 T) := prod_mem fun i _ => inv_mem (intermediateFieldSubsetAdjoinMem _ i)
  have p0 : p ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (hy.ne_zero i)
  have pu := h.one p mulIdentity_5 p0
  have gp : ∀ (g : L ≃ₐ[submoduleMatrix_5 T] L), g (DDImpl δ (submoduleRatFunc N k) (p ^ D * f)) = p ^ D * g x := fun g => by
    have : g p = p := g.commutes ⟨p, submoduleMatrixBound T mulIdentity_5⟩
    rw [mulIdentity_324 δ (valueEqZero_468 δ d1 (pow_mem mulIdentity_5 D)), map_mul, map_pow, this]
  have inf : ∀ V : ValuationSubring L, (∀ x, mvPolynomialInProof_87 (fun i => (matrixInProof_43 T i)⁻¹) x ∈ V) → T 0 ∈ V →
      p ∈ V ∧ (∀ i, T i * p ∈ V) ∧ mvPolynomialInProof_8 T J * p ^ C ∈ V ∧ p ^ D * f ∈ V := fun V a1 a2 => by
    have a3 : ∀ i, (matrixInProof_43 T i)⁻¹ ∈ V := fun i => by simpa using a1 (MvPolynomial.X i)
    have pV : p ∈ V := prod_mem fun i _ => a3 i
    have a4Impl : ∀ i, T i * p ∈ V := Fin.cases (mul_mem a2 pV) fun i => by
      rw [hp, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), mul_inv_cancel_left₀ (hy.ne_zero i)]
      exact prod_mem fun i _ => a3 i
    have vp : 0 < V.valuation p := zero_lt_iff.2 (V.valuation.ne_zero_iff.2 p0)
    have g1 : 1 ≤ (V.valuation p)⁻¹ := (one_le_inv₀ vp).2 ((V.valuation_le_one_iff _).2 pV)
    have g2 : ∀ i, V.valuation (T i) ≤ (V.valuation p)⁻¹ := fun i => by
      rw [← one_mul (V.valuation p)⁻¹, le_mul_inv_iff₀ vp, ← map_mul]; exact (V.valuation_le_one_iff _).2 (a4Impl i)
    have continuousLinearMapInProof : ∀ (a : L) (m : ℕ), V.valuation a ≤ (V.valuation p)⁻¹ ^ m → a * p ^ m ∈ V := fun a m ha => by
      rw [← V.valuation_le_one_iff, map_mul, map_pow]
      exact (mul_le_mul' ha le_rfl).trans_eq (by rw [← mul_pow, inv_mul_cancel₀ vp.ne', one_pow])
    exact ⟨pV, a4Impl, continuousLinearMapInProof _ _ (valuationLePow_8 g1 g2 hC), mul_comm f _ ▸ continuousLinearMapInProof _ _ ((h6Impl _ L T hT f D B₀ b0Impl).1 hf V _ g1 g2)⟩
  obtain ⟨G', hG'⟩ := h.valuationEqOne_2 δ (mvPolynomialInProof_379 (y := matrixInProof_43 T) r1 fun _ => .inr rfl) isUnitMvPolynomial_2 d0 d1 (f := p ^ D * f) (c := p ^ D * c)
    (mul_mem FCondition (pow_mem (submoduleMatrixBound T mulIdentity_5) (C + 1))) (mul_mem (hκ.k (mvPolynomialInProof n J)) (pow_mem mulIdentity_5 (C + 1)))
    (mul_ne_zero j0Impl (pow_ne_zero _ p0)) (by rw [← sub_mul, map_mul, map_pow, pu, one_pow, mul_one]; exact hO.isLocalRingIffValuation J)
    (fun V a1 a2 => by rw [pow_succ, ← mul_assoc]; exact mul_mem (inf V a1 a2).2.2.1 (inf V a1 a2).1)
    (fun V a1 a2 => (inf V a1 a2).2.2.2) (submoduleRatFunc N k) k
    (fun V a1 a2 a3 => by
      obtain ⟨i1Impl, i2Impl, i3Impl, -⟩ := inf V a1 a2
      have z0 := h.ne
      have i4Impl : p⁻¹ ∈ V := by
        convert mul_mem (mul_mem a2 i3Impl) a3 using 1; field_simp; ring
      rw [mulIdentity_324 δ (valueEqZero_468 δ d1 (pow_mem mulIdentity_5 D))]
      refine mul_mem (pow_mem i1Impl D) (equivPerm V (fun i => ?_) (fun q => by simpa using a1 (MvPolynomial.C q)) ?_)
      · simpa [p0] using mul_mem (i2Impl i) i4Impl
      · convert mul_mem (pow_mem i1Impl (C + 1)) a3 using 1; field_simp)
    (fun g => by rw [gp, map_mul, map_pow, pu, one_pow, one_mul]; exact hXMemValuationSubring g) B g (mul_mem (pow_mem mulIdentity_5 D) hc) (by
      simp only [gp, mul_div_assoc, ← Finset.mul_sum]
      rwa [← mul_sub, map_mul, map_pow, pu, one_pow, one_mul])
  have hdegImpl := (r2 G (D + (C + 1) * k)).2 ⟨G', by
    rw [← mvPolynomialIdentity_57, ← mvPolynomialIdentity_57, hG, hG']; ring⟩
  have singleIdentity : T 0 ^ (e + k) * (mvPolynomialInProof_8 T Δ * (x / T 0 ^ k)) = T 0 ^ e * mvPolynomialInProof_8 T Δ * x := by
    have := h.ne; field_simp; ring
  have ga : ∀ g : L ≃ₐ[submoduleMatrix_5 T] L, g (mvPolynomialInProof_8 T Δ * (x / T 0 ^ k)) = mvPolynomialInProof_8 T Δ * (g x / T 0 ^ k) := fun g => by
    rw [map_mul, mvPolynomialInProof_10, (subfieldClosureSubfield hT.1).subgroupEquiv_2]
  have posOfNeZero : mvPolynomialInProof_8 T Δ * (x / T 0 ^ k) ∈ subringInProof_15 T := subringIffIsIntegralElem.2 ((subfieldClosureSubfield hT.1).bMemO (MvPolynomial.X 0) (e + k)
    (by rw [← subringIffIsIntegralElem, aevalIdentity_32, MvPolynomial.aeval_X, singleIdentity]; exact hΔ.1) fun π hπ natDegreeBound =>
      ⟨O, hO.elimInProof MvPolynomial.X_prime hπ natDegreeBound, fun g => ga g ▸ mul_mem (hO Δ).1 (zMemO_2 g)⟩)
  have dl := (finrankPos (mul_mem (aevalMemAdjoin intermediateFieldInProof_13 toAffinePoint_51 Δ) (div_mem algebraMapRatFunc (pow_mem (toAffinePoint_51 0) k)))).trans_eq hN
  have s1 := ((h4 _ L T hT _ D₁ B₁ b1Impl).2.2 0 (e + k) posOfNeZero (singleIdentity ▸ hΔ)).mono le_rfl (B' := N * (2 * B₁) ^ N)
    (mul_le_mul (Nat.cast_le.2 dl) (pow_le_pow_right₀ (by linarith) dl) (by positivity) (by positivity))
  have cBImpl : B.card ≤ N := (Finset.card_le_univ B).trans_eq ((AlgHom.card (submoduleMatrix_5 T) intermediateFieldInProof_13 L).trans hN)
  have s2 := (HsImpl.mprInProof B fun ι _ => s1.subgroupEquiv_2 (g ι)).mono le_rfl (B' := N * (N * (2 * B₁) ^ N))
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 cBImpl) (by positivity))
  simp only [ga, ← Finset.mul_sum] at s2
  have l2Impl : O.valuation (mvPolynomialInProof_8 T Δ * A - mvPolynomialInProof_8 (matrixInProof_43 T) (mvPolynomialInProof n Δ) * c) < 1 := by
    rw [show mvPolynomialInProof_8 T Δ * A - mvPolynomialInProof_8 (matrixInProof_43 T) (mvPolynomialInProof n Δ) * c = (mvPolynomialInProof_8 T Δ - mvPolynomialInProof_8 (matrixInProof_43 T) (mvPolynomialInProof n Δ)) * A + mvPolynomialInProof_8 (matrixInProof_43 T) (mvPolynomialInProof n Δ) * (A - c)
      by ring]
    refine O.valuation.map_add_lt ?_ ?_ <;> rw [map_mul]
    · exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 IdealMvPolynomialCondition_12)) (hO.isLocalRingIffValuation Δ)
    · exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (h.zModIff (hκ.k _)))) l
  obtain ⟨F, hF⟩ := h.cIdentity_23 hκ h.lt ((isIntegralIffPolynomial _).2 fun V hV => aMemO.1 s2.1 V
    (Fin.cases (by simpa using hV X) fun i => by simpa using hV (Polynomial.C (MvPolynomial.X i))))
    (mul_mem (hκ.k _) hc) l2Impl
  exact ⟨c, G, F, l, hdegImpl, hG, h.matrixEqFinitePlace ext hT.1 s2 (hF ▸ l2Impl), hF⟩

end SiegelModularVarieties.IntegralClosureBounds
