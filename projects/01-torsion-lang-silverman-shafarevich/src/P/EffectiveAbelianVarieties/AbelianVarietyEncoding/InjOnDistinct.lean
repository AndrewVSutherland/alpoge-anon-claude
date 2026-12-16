import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.MatrixCondition2

namespace ExplicitAbelianVarieties.AckCondition

open GaloisIsCommMonObjOfIsProperOfTheory NumberField Module Height BotLtDvdMulTheory in
theorem sMembership_13 : ∀ (n : ℕ) (K : snocLast) [NumberField K] (G : Type) [Monoid G]
    [Fintype G], Module.finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n → Fintype.card G ≤ n →
    ∃ S : Finset (DualCondition K →* G), S.card ≤ sumInProof_8 n ∧ ∀ ρ : DualCondition K →* G,
      (∃ Z : Finset AlgebraicNumbers, ∀ s : DualCondition K, (∀ z ∈ Z, s.1 z = z) → ρ s = 1) →
      (∀ (w : MatrixSubmoduleArithmeticAction K) (E : RankMatrixCondition w) (s : DualCondition K), n < E.p → SubalgebraMatrixCondition E.e 1 s.1 → ρ s = 1) → ρ ∈ S := by
  classical
  unfold sumInProof_8
  intro n K _ G _ _ hK hG
  obtain ⟨Z, c, m⟩ := xMemZ (flatMapComputableGt ((factorialInProof_38 n * factorialInProof_38 n) ^ factorialInProof_38 n *
    2 ^ factorialInProof_38 n * factorialInProof_38 n ^ factorialInProof_38 n) (factorialInProof_38 n + 1))
  rw [← sumInProof_2] at c
  let ι : AlgebraicNumbers →+* ℂ := (IsAlgClosed.lift : AlgebraicNumbers →ₐ[ℚ] ℂ)
  let P (x : ℂ × (Z → G)) (ρ : DualCondition K →* G) : Prop :=
    ∃ a, ι a = x.1 ∧ ∀ s : DualCondition K, ∃ z : Z, ι (s.1 a) = z ∧ ρ s = x.2 z
  refine ⟨(Z ×ˢ Finset.univ).image fun x => if h : ∃ ρ, P x ρ then h.choose else 1,
    Finset.card_image_le.trans ?_, fun ρ h u => ?_⟩
  · rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_coe]
    exact Nat.mul_le_mul c ((Nat.pow_le_pow_left hG _).trans (Nat.pow_le_pow_right (finrank_pos.trans_le hK.1) c))
  obtain ⟨L, _, a, d, l, k⟩ := existsNumberFieldFinrank_3 hK hG h u
  have mem (s : DualCondition K) : ι (s.1 a) ∈ Z := by
    obtain ⟨q, p, o, r⟩ := foldrEqZero (ι.comp (s.1.toRingHom.comp (algebraMap L AlgebraicNumbers))) d l
    exact m _ q p o r
  have p : P (ι a, fun z => if h : ∃ s : DualCondition K, ι (s.1 a) = z then ρ h.choose else 1) ρ :=
    ⟨a, rfl, fun s => ⟨⟨_, mem s⟩, rfl, by
      have h : ∃ t : DualCondition K, ι (t.1 a) = ι (s.1 a) := ⟨s, rfl⟩
      dsimp only
      rw [dite_eq_left h]
      exact k _ _ (ι.injective h.choose_spec).symm⟩⟩
  refine Finset.mem_image.2 ⟨_, Finset.mem_product.2 ⟨mem 1, Finset.mem_univ _⟩,
    (dite_eq_left ⟨ρ, p⟩).trans (MonoidHom.ext fun s => ?_)⟩
  obtain ⟨b, hb, q⟩ := (⟨ρ, p⟩ : ∃ ρ, P _ ρ).choose_spec
  obtain ⟨b', hb', q'⟩ := p
  obtain ⟨z, z₁, z₂⟩ := q s
  obtain ⟨z', z₃, hLtTwoPowSelf⟩ := q' s
  rw [z₂, hLtTwoPowSelf, Subtype.ext (z₁.symm.trans ((ι.injective (hb.trans hb'.symm) ▸ rfl : ι (s.1 b) = ι (s.1 b')).trans z₃))]

open Matrix

variable {β n S : ℕ}

theorem MatrixCondition_6.isUnitEqE (s : MatrixCondition_6 β n S) (k : ℕ) :
    ∃ R : ∀ g, Finset (Matrix (ComplexCarrier g) (ComplexCarrier g) ℝ × Matrix (ComplexCarrier g) (ComplexCarrier g) ℤ),
      (∀ g, (R g).card ≤ rangeFactorial_4 β S k) ∧ NumberFieldAlgebraicNumbersCondition_2 β n fun {_ _ _ g} F =>
        ∀ E, MatrixAlternatingPosDefComplexData F.complex E k.factorial → ∃ x ∈ R g, ∃ a, IsUnit a ∧ ComplexCondition_2 F.complex x.1 a ∧
          aᵀ * x.2 * a = E := by
  classical
  obtain ⟨low, q⟩ := And.intro (s.factorialInProof_45 k) logHeightBound_5
  obtain ⟨M, e, M₀, h8Impl, level⟩ : ∃ M : ℕ → ℕ, (∀ g, 8 * factorialInProof_6 g = M g) ∧ (∀ g, M g ≠ 0) ∧ (∀ g, 8 ∣ M g) ∧
      ∀ g, factorialInProof_6 g ∣ M g :=
    ⟨_, fun _ => rfl, fun g => by unfold factorialInProof_6; positivity, fun _ => dvd_mul_right _ _,
      fun _ => dvd_mul_left _ _⟩
  obtain ⟨Y, y⟩ : ∃ Y : ℕ → ℕ, ∀ g,
    factorialTowerConst (β + M g + k.factorial) + factorialInProof_44 β S k + (g + g + 1 + M g) = Y g := ⟨_, fun _ => rfl⟩
  have sum : ∀ g ≤ β, sumInProof_5 g (M g) (3 ^ (ackCondition (Y g) + Y g)) * 2 ^ k.factorial ^ (g + g) ≤
      rangeFactorial_4 β S k := fun g o => by
    simp only [rangeFactorial_4, e, y]
    exact Finset.single_le_sum (f := fun g => sumInProof_5 g (M g) (3 ^ (ackCondition (Y g) + Y g)) *
      2 ^ k.factorial ^ (g + g)) (fun _ _ => Nat.zero_le _) (Finset.mem_range_succ_iff.2 o)
  generalize rangeFactorial_4 β S k = B, factorialInProof_44 β S k = G, ackCondition = Q at low q y sum ⊢
  clear s
  have k₀ := k.factorial_ne_zero
  have := NeZero.mk k₀
  choose R c m using fun g =>
    mulIdentity_262 (M₀ g) (h8Impl g) (level g) (3 ^ (Q (Y g) + Y g))
  choose S' c' m' using fun g => existsCardCode (R g ×ˢ Finset.univ)
    fun x y t => MatrixIsUnitCondition_4.isomorphicImpl (g := g) (x := x) (y := y) (t := t) k₀
  refine ⟨fun g => if g ≤ β then S' g else ∅, fun g => ?_, fun K _ A σ g F hb hg hK good E hE => ?_⟩
  · beta_reduce
    split_ifs with hg
    · refine (c' g).trans (le_trans ?_ (sum g hg))
      rw [Finset.card_product]
      exact Nat.mul_le_mul (c g) (by simp)
    · exact Nat.zero_le _
  obtain rfl := F.dim_eq
  obtain ⟨Ω, N, X, s, d, mapsToIdentity, f⟩ := mulIdentity_43 F.periodComplex hE.alternating hE.positive
  obtain ⟨E', hEImpl⟩ := hE.exponent
  have i : E' * (Xᵀ * -J _ ℤ) * X = k.factorial • 1 := by rw [Matrix.mul_assoc, f, hEImpl]
  have cast (m : ComplexCarrier _ → ℤ) :
      (F.period *ᵥ fun i => (m i : ℂ)) = N *ᵥ matrixInProof_84 Ω *ᵥ fun i => ((X *ᵥ m) i : ℂ) := by
    rw [← mapsToIdentity, ← mulVec_mulVec, ← mulVec_mulVec]
    congr 2
    ext i
    simp [mulVec, dotProduct]
  have cover : ValuationSubringRegularOnCondition F.exp.ker Ω k.factorial := by
    refine ⟨s, N, d, fun v q => ((F.kernel _).1 q).elim fun m q => ⟨X *ᵥ m, Eq.symm
      (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 d.isUnit) (q.trans (cast m)))⟩, ?_⟩
    rintro _ ⟨v, rfl⟩
    refine (F.kernel _).2 ⟨(E' * (Xᵀ * -J _ ℤ)) *ᵥ v, ?_⟩
    rw [cast, mulVec_mulVec v, mulIdentity_266 k₀ i, smul_mulVec, one_mulVec, ← mulVec_smul]
    exact congrArg _ (map_nsmul ((matrixInProof_84 Ω).mulVecLin.toAddMonoidHom.comp
      ((Int.castAddHom ℂ).compLeft _)) _ v).symm
  have small := low K A _ _ _ _ hb hg hK good F.parameterExp Ω cover
  obtain ⟨L, _, z, rfl, deg⟩ := cover.algebraMapEqZero_2 k₀ (M₀ (GaloisIsCommMonObjOfIsProperOfTheory.dim A)) (h8Impl _) hb hg good F.parameterExp
  replace deg := y _ ▸ le_add_right (le_add_right deg)
  obtain ⟨Ω, mem, T, U, t, u⟩ := m _ L z ((le_add_left deg).trans (Nat.lt_pow_self (by decide)).le)
    (mulHeightLePow ((q _ _ 1 _ _ L z _ (y _ ▸ le_add_left le_rfl) one_ne_zero (M₀ _) deg z.pNeEval
      (small.mono (y _ ▸ le_add_right le_add_self)) (leRfl_8 _)).trans (Nat.cast_le.2 le_self_add)))
  simp only [hg, ite_true]
  exact m' _ (F.complex, E) _ (Finset.mem_product.2 ⟨mem, Finset.mem_univ _⟩)
    (zMod_103 d (mapsToIdentity ▸ F.periodComplex) f i t u)

open GaloisIsCommMonObjOfIsProperOfTheory
open private mvPolynomialEqAeval_3 oneIdentity_75 AlgebraicNumbersChartOpensComplex.lawEqOne ComplexCondition_2.mul ComplexCondition_2.fderivIdentity fIdentity_17
  mulIdentity_258 from P.EffectiveAbelianVarieties.RiemannForms.FunPropGood

theorem MatrixCondition_6.injOnDistinct (s : MatrixCondition_6 β n S) : ∀ g ≤ β, MatrixCondition_8 g (min β n) n (rangeFactorialFactorial β n S) := by
  classical
  unfold rangeFactorialFactorial
  intro g hg K _ A hd hD hA good
  obtain ⟨hSqrtBound_3, hd⟩ := le_min_iff.1 hd
  obtain ⟨⟨χ, hχ⟩, f⟩ := algebraMapAlgebraicNumbers K
  let e : AlgebraicNumbers →+* ℂ := (IsAlgClosed.lift (R := ℚ) (S := AlgebraicNumbers) (M := ℂ)).toRingHom
  have F : ∀ i, AlgebraicNumbersChartOpensComplex (A i) e g := fun i => hA i ▸ (f (A i) e).1.some
  obtain ⟨R, hS, p⟩ := s.isUnitEqE (factorialInProof_12 β S)
  have hn : n + 3 ≤ 3 ^ (2 * β * (2 * β)) + n + 3 := Nat.add_le_add_right (Nat.le_add_left _ _) _
  obtain ⟨U, hU, t⟩ := sMembership_13 (3 ^ (2 * β * (2 * β)) + n + 3) K (Matrix (ComplexCarrier g) (ComplexCarrier g) (ZMod (3 : ℕ+)))
    ⟨hd.trans (le_of_add_le_left hn), hD.trans (le_of_add_le_left hn)⟩ (by
      have : Fintype.card (Matrix (ComplexCarrier g) (ComplexCarrier g) (ZMod (3 : ℕ+))) = 3 ^ ((g + g) * (g + g)) := by
        rw [← Nat.card_eq_fintype_card, Matrix.card_matrix, Nat.card_zmod]
        simp
      rw [this, add_assoc]
      exact (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul (by omega) (by omega))).trans (Nat.le_add_right _ _))
  choose E hE hinv using fun i => s.singleEqMul_2 K (A i) e g (F i) hSqrtBound_3 hg ⟨hd, hD⟩ (good i) χ hχ
  choose x hx a ha hlinImpl edgeInProof_6 using fun i => p K (A i) e g (F i) hSqrtBound_3 hg ⟨hd, hD⟩ (good i) (E i) (hE i)
  choose b hb using fun i => (ha i).exists_right_inv
  have hmem : ∀ i, mvPolynomialEqAeval_3 (F i).law 3 (hb i) ∈ U := fun i => t _
    (((f (A i) e).2 g (F i) 3).imp fun Z hZImpl s hs => oneIdentity_75 (hb i) (hZImpl s hs))
    fun w E s hp hs => oneIdentity_75 (hb i) (AlgebraicNumbersChartOpensComplex.lawEqOne (F i) E
      (good i w E ((le_of_add_le_left hn).trans_lt hp)) (N := 3) ((le_of_add_le_right hn).trans_lt hp) hs)
  obtain ⟨i, -, i', -, hNeInProof, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.univ) (t := R g ×ˢ U)
    (f := fun i => (x i, mvPolynomialEqAeval_3 (F i).law 3 (hb i)))
    (by rw [Finset.card_product, Finset.card_fin]; exact Nat.lt_succ_of_le (Nat.mul_le_mul (hS g) hU))
    fun i _ => Finset.mem_coe.2 (Finset.mem_product.2 ⟨hx i, hmem i⟩)
  obtain ⟨hxx, httImpl⟩ := Prod.mk.inj heq
  have lin : ComplexCondition_2 (F i).complex (F i').complex (b i' * a i) :=
    ComplexCondition_2.mul (ComplexCondition_2.fderivIdentity (hlinImpl i') (hb i')) (hxx ▸ hlinImpl i)
  have inv : b i * a i' * (b i' * a i) = 1 := by
    rw [mul_assoc, ← mul_assoc (a i'), hb i', one_mul, mul_eq_one_comm.1 (hb i)]
  have keep : (b i' * a i)ᵀ * E i' * (b i' * a i) = E i := by
    calc _ = (a i)ᵀ * ((a i' * b i')ᵀ * (x i').2 * (a i' * b i')) * a i := by
          simp only [← edgeInProof_6 i', transpose_mul, mul_assoc]
      _ = E i := by rw [hb i', transpose_one, one_mul, mul_one, ← hxx, edgeInProof_6 i]
  obtain ⟨conj, iso⟩ := linearUnit K (A i) (A i') e g (F i) (F i') _ lin
  obtain ⟨u, φ, hφ, -⟩ := iso (IsUnit.of_mul_eq_one_right _ inv) fun s => by
    obtain ⟨f', complexCondition, cf'⟩ := conj s
    rwa [fIdentity_17 (hE i) (Nat.factorial_ne_zero _) inv lin complexCondition keep ((Group.isUnit s).map (F i).law)
      (hinv i s) (hinv i' s) cf' (N := 3) le_rfl (mulIdentity_258 (hb i) (hb i') httImpl s)] at cf'
  exact ⟨i, i', hNeInProof, u, φ, hφ⟩

end ExplicitAbelianVarieties.AckCondition
