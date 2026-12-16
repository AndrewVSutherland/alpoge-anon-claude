import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.QuotientAddGroupDotProductNeg
set_option autoImplicit false
noncomputable section
namespace PureShimura.ChevalleyGroups.Decompositions
open Matrix PureShimura.L
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
variable {n l : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {R : Type} [CommRing R] {Λ : LtImpl l} {A : Subring R} {Ψ toAffinePoint_50 : Set (Fin l → ℤ)}
variable {i j : Fin n} {m : ℤ} {ν μ : Fin l → ℤ} {g g' : FlipCondition n R}

open IsLocalRing
variable {K : Type} [Field K] {O : ValuationSubring K} {ϖ : Kˣ} {ρ : K → K} {s : List (Fin n)}
variable (O ϖ ρ) in
def subsemiringMvPolynomial (r : ℕ) : Type := {z : K // ρ z = z ∧ ϖ.1 ^ r * z ∈ O.toSubring}
theorem cardIdentity_108 (d : IsNoetherianRingMaximalIdeal O ϖ) (σ : mvPowerSeries_2 O.toSubring ρ) (r : ℕ) : Nat.card (subsemiringMvPolynomial O ϖ ρ r) = Nat.card (ResidueField O) ^ r := by
  obtain ⟨finrankEqProd, h, e⟩ := d
  haveI : IsPrincipalIdealRing O := ⟨fun I => IsBezout.isPrincipal_of_FG I (IsNoetherian.noetherian I)⟩
  have p0 := pow_ne_zero r ϖ.ne_zero
  have ne : maximalIdeal O ≠ ⊥ := by
    rw [e, Ne, Ideal.span_singleton_eq_bot]; exact fun z => ϖ.ne_zero (congrArg Subtype.val z)
  refine (Nat.card_eq_of_bijective (fun z : subsemiringMvPolynomial O ϖ ρ r => Ideal.Quotient.mk (maximalIdeal O ^ r) ⟨_, z.2.2⟩)
    ⟨fun z z' f => ?_, fun ξ => ?_⟩).trans (cardQuot_pow_of_prime ne)
  · have f := Ideal.Quotient.eq.1 f
    rw [e, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at f
    obtain ⟨c, hc⟩ := f
    have hc : ϖ.1 ^ r * z.1 - ϖ.1 ^ r * z'.1 = ϖ.1 ^ r * c.1 := congrArg Subtype.val hc
    rw [← mul_sub, mul_right_inj' p0] at hc
    exact Subtype.ext (z.2.1.symm.trans ((σ.eq _ _ (hc ▸ c.2)).trans z'.2.1))
  · obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective ξ
    have k : ϖ.1 ^ r * ρ (b.1 / ϖ.1 ^ r) - b.1 = ϖ.1 ^ r * (ρ (b.1 / ϖ.1 ^ r) - b.1 / ϖ.1 ^ r) := by rw [mul_sub, mul_div_cancel₀ _ p0]
    refine ⟨⟨ρ (b.1 / ϖ.1 ^ r), σ.eq _ _ (σ.sub _), ?_⟩, Ideal.Quotient.eq.2 ?_⟩
    · rw [eq_add_of_sub_eq k]; exact add_mem (mul_mem (pow_mem h _) (σ.sub _)) b.2
    · rw [e, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      exact ⟨⟨_, σ.sub _⟩, Subtype.ext k⟩
theorem MemToSubringFacToSubringData.isUnitIffEval (φ : MemToSubringFacToSubringData O ϖ) {r : ℤ} (h : 0 < r) {z : O.toSubring} {b} (hb : b ∈ O.toSubring) (e : z.1 = (ϖ ^ r).1 * b) : ¬IsUnit z := fun u => by
  obtain ⟨t, t1, t2⟩ := mulEqOne_25 u
  have : (ϖ ^ (-r)).1 ∈ O.toSubring := by
    rw [_root_.zpow_neg, Units.inv_eq_of_mul_eq_one_right (by rw [← mul_assoc, ← e, t2] : (ϖ ^ r).1 * (b * t) = 1)]
    exact mul_mem hb t1
  have := (φ.pow _).1 this
  omega
theorem MemToSubringFacToSubringData.evalLePow (φ : MemToSubringFacToSubringData O ϖ) {z : O.toSubring} (h : ¬IsUnit z) : (ϖ ^ (-1 : ℤ)).1 * z.1 ∈ O.toSubring := by
  by_cases z0 : z.1 = 0
  · rw [z0, mul_zero]; exact zero_mem _
  obtain ⟨a, e⟩ := isUnit_iff_ne_zero.2 z0
  obtain ⟨r, ε, p, rfl⟩ := φ.fac a
  rw [← e, Units.val_mul, ← mul_assoc, ← Units.val_mul, ← _root_.zpow_add]
  refine mul_mem ((φ.pow _).2 (by_contra fun f => h (IsUnit.of_mul_eq_one ⟨_, mul_mem ((φ.pow (-r)).2 (by omega)) p.2⟩
    (Subtype.ext ?_)))) p.1
  show z.1 * ((ϖ ^ (-r)).1 * ε⁻¹.1) = 1
  rw [← e, ← Units.val_mul, ← Units.val_mul, _root_.zpow_neg, ← mul_inv, mul_inv_cancel, Units.val_one]
theorem injectiveTensorProduct {M M' : FlipCondition n A} (h : A.subtype.mapMatrix M = A.subtype.mapMatrix M') : M = M' :=
  Matrix.ext fun a b => Subtype.ext (existsNeZeroInjective h a b)
theorem valueEqZero_701 (σ : mvPowerSeries_2 O.toSubring ρ) {r} (h : r = 0) (z : subsemiringMvPolynomial O ϖ ρ r) : z.1 = 0 := by
  subst h
  obtain ⟨z, p, q⟩ := z
  exact p.symm.trans ((σ.eq z 0 (by simpa using q)).trans σ.zero)
theorem StdIsUnitSepKaData.cNePolynomial [IsLocalRing A] (γ' : StdIsUnitSepKaData H A) {ϖ : Rˣ} {ρ : R → R} (hϖ : ϖ.1 ∈ A)
    (nu : ∀ {r : ℤ}, 0 < r → ∀ {z : A} {b}, b ∈ A → z.1 = (ϖ ^ r).1 * b → ¬IsUnit z)
    (natDegreeBound : ∀ {z : A}, ¬IsUnit z → (ϖ ^ (-1 : ℤ)).1 * z.1 ∈ A) (factorialBound : SubringIsUnitCondition H A Λ) (σ : mvPowerSeries_2 A ρ)
    (nd : s.Nodup) (hs : ∀ i, i ∈ s ↔ H.wt i ∈ mvPolynomialInProof_3 Λ ν 0) {u y : FlipCondition n A} (hu : u ∈ U H ⊤ {v | v ∈ mvPolynomialInProof_3 Λ μ 0 ∧ 0 < v ⬝ᵥ ν})
    (hy : y ∈ PrImpl H _ Λ ν) : ∃ a : MatrixMvPolynomialCondition n R, (∀ i, i ∉ s → a i = 0) ∧ (∀ i, ρ (a i) = a i) ∧
      (∀ i, (ϖ ^ (H.wt i ⬝ᵥ ν)).1 * a i ∈ A) ∧ (∀ i, H.wt i ⬝ᵥ μ ≤ 0 → (ϖ ^ (-1 + H.wt i ⬝ᵥ ν)).1 * a i ∈ A) ∧
      unpairPair H Λ A (A.subtype.mapMatrix (u * y) * H.finrankEqSubmodule ν ϖ) (H.finrankEqSubmodule ν ϖ * F H s a) := by
  have γ := (γ'.map A.subtype).toTwoFamGenSymData
  obtain ⟨v, v1, v0, m, m1, v', v2, rfl⟩ := γ'.residueEqEvalGt factorialBound hy
  have u1 := subtypeMemMvPolynomial γ'.two (mul_mem (gMemMvPolynomial_3 hu fun i _ q => ⟨q.1.1, q.2⟩) v1)
  have prodEqMul := generalLinearGroupMembership γ'.two m1
  have h1 := (((submoduleZMod_26 hϖ (subtypeMemMvPolynomial γ'.two v2) fun i _ p => ⟨p.1, by have := p.2; rw [dotProduct_neg] at this; omega⟩).mul _).trans
    ⟨_, biSupMonoComapLe inf_le_left prodEqMul, mulIdentity_231 prodEqMul (fun v p => neg_eq_zero.1 ((dotProduct_neg _ _).symm.trans (subalgebraIff.1 p).2)) ϖ⟩).mul
      (A.subtype.mapMatrix (u * v))
  have pi := powIdentity_13 (H := H) ν ϖ
  obtain ⟨W, w1Impl, w2Impl⟩ := mulIdentity_81 (subringMembership_5 (-ν) ϖ) (gMemMvPolynomial_2 u1)
  have submoduleExpSym : H.finrankEqSubmodule ν ϖ * W = A.subtype.mapMatrix (u * v) * H.finrankEqSubmodule ν ϖ := by
    rw [← mul_one W, ← mul_eq_one_comm.1 pi, ← mul_assoc W, ← w2Impl, ← mul_assoc, ← mul_assoc, pi, one_mul]
  obtain ⟨a, a1, a2, z, z1Impl, z2Impl⟩ := coeffEqIsLocalRing γ nd hs σ w1Impl
  obtain ⟨M, p1, p2⟩ := submonoidClosureLe (P := fun z => ∃ M : FlipCondition n A, (residue A).mapMatrix M = 1 ∧
    H.finrankEqSubmodule ν ϖ * z = A.subtype.mapMatrix M * H.finrankEqSubmodule ν ϖ) ⟨1, map_one _, by rw [map_one, one_mul, mul_one]⟩
    (fun i _ q b r => ⟨x H i ⟨_, mul_mem (powMemA hϖ q.2.le) r⟩, by
      rw [mapMatrixIdentity_3 _ γ'.two, (residue_eq_zero_iff _).2 (nu q.2 r rfl), oneIdentity_9], by rw [mapMatrixIdentity_3 _ γ'.two, mulEqPow_4]; rfl⟩)
    (fun _ _ ⟨M, p, q⟩ ⟨M', p', q'⟩ => ⟨M * M', by rw [map_mul, p, p', one_mul], by
      rw [← mul_assoc, q, mul_assoc, q', map_mul, mul_assoc]⟩) z1Impl
  have e1 : F H s (fun i => (ϖ ^ (H.wt i ⬝ᵥ ν)).1 * a i) = A.subtype.mapMatrix (u * v * M) := by
    rw [← mul_one (F H s _), ← pi, ← mul_assoc, ← mulEqPow_21, z2Impl, ← mul_assoc, submoduleExpSym, mul_assoc _ _ z, p2, map_mul _ _ M, mul_assoc, mul_assoc, pi,
      mul_one]
  have a3 := aMembership_20 γ γ'.toTwoFamGenSymData nd hs (a := fun i => (ϖ ^ (H.wt i ⬝ᵥ ν)).1 * a i) (fun i q => by simp only [a1 i q, mul_zero])
    fun i j => by rw [e1]; exact ((u * v * M) i j).2
  have e2 : F H s (fun i => (⟨_, a3 i⟩ : A)) = u * v * M := injectiveTensorProduct (by rw [mapMatrixIdentity_12 _ γ'.two]; exact e1)
  have e3Impl := congrArg (residue A).mapMatrix e2
  rw [mapMatrixIdentity_12 _ γ'.two, map_mul, map_mul, v0, p1, mul_one, mul_one] at e3Impl
  refine ⟨a, a1, a2, a3, fun i q => ?_, (unpairPair.of_eqImpl (by simp only [map_mul, mul_assoc])).trans (h1.trans (unpairPair.symm ⟨z, gMembership_2 z1Impl, ?_⟩ γ))⟩
  · have := natDegreeBound ((residue_eq_zero_iff _).1 (valueEqZero_657 (γ'.map (residue A)).toTwoFamGenSymData nd hs (fun j r => by
      rw [show (⟨_, a3 j⟩ : A) = 0 from Subtype.ext (by simp [a1 j r]), map_zero])
      (e3Impl ▸ gMemMvPolynomial_3 (mapMatrixMemTop_2 _ γ'.two hu) fun _ _ c => c.1) q))
    rwa [_root_.zpow_add, Units.val_mul, mul_assoc]
  · rw [z2Impl, ← mul_assoc, submoduleExpSym]
theorem submoduleEqIntegralBound (γ : TwoFamGenSymData H R) : (g * ·) '' (G H Λ A : Set (FlipCondition n R)) = (g' * ·) '' G H Λ A ↔ unpairPair H Λ A g g' :=
  ⟨fun h => let ⟨k, p, q⟩ := h.le ⟨1, one_mem _, mul_one g⟩; ⟨k, p, q.symm⟩, fun h => Set.ext fun _ =>
    ⟨fun ⟨k, p, q⟩ => let ⟨k', p', q'⟩ := unpairPair.trans ⟨k, p, q.symm⟩ h; ⟨k', p', q'.symm⟩,
      fun ⟨k, p, q⟩ => let ⟨k', p', q'⟩ := unpairPair.trans ⟨k, p, q.symm⟩ (h.symm γ); ⟨k', p', q'.symm⟩⟩⟩

def ForAllDataValuationSubringCondition_3 : Prop := ForAllDataInProof fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F) ϖ (q : ℕ), IsNoetherianRingMaximalIdeal O ϖ → SubringLamCondition c O.toSubring →
  0 < q → Nat.card (ResidueField O) = q → ∀ ν (s : Finset _), (∀ i, i ∈ s ↔ H.wt i ∈ Λ) → ∃ m : ℕ,
    Set.encard {S : Set (FlipCondition _ F) | ∃ k ∈ G H Λ O.toSubring, S = (k * H.finrankEqSubmodule ν ϖ * ·) '' G H Λ O.toSubring} = m ∧
      q ^ ∑ i ∈ s, (H.wt i ⬝ᵥ ν).toNat ≤ m ∧ q * m ≤ (q + c) * q ^ ∑ i ∈ s, (H.wt i ⬝ᵥ ν).toNat
theorem factorialBoundHaveI_2 (factorialBound : NumberFieldFinrankCondition_2) : ForAllDataValuationSubringCondition_3 := fun n l H σ => by
  classical
  obtain ⟨c, hc⟩ := existsIsLocalRingIsUnit factorialBound σ
  refine ⟨c + n ^ n * n + 1, by omega, fun Λ K _ O ϖ q d ok q0 hq ν t ht => ?_⟩
  haveI : IsLocalRing O.toSubring := inferInstanceAs (IsLocalRing O)
  obtain ⟨γ', b⟩ := hc _ (by omega) _ ok.mvPolynomialIdentity
  have γ := (γ'.map O.toSubring.subtype).toTwoFamGenSymData
  obtain ⟨ρ, τ⟩ := freeAlgebraLePow O.toSubring
  obtain ⟨s, nd, -, hs⟩ := mvPolynomialEqRange (H := H) (mvPolynomialInProof_3 Λ ν 0)
  obtain ⟨r, r1, r2⟩ := γ'.submoduleZModEqAlg (Λ := Λ) (A := ⊤) (γ'.map (Subring.topEquiv (R := O.toSubring)).symm.toRingHom).two
  obtain ⟨e, e1, e2, starIdentity_2⟩ : ∃ e : Fin n → ℕ, (∀ i ∈ s, (e i : ℤ) = H.wt i ⬝ᵥ ν) ∧ (∀ i, i ∉ s → e i = 0) ∧
      ∑ i ∈ t, (H.wt i ⬝ᵥ ν).toNat = ∑ i, e i := by
    refine ⟨fun i => if i ∈ t then (H.wt i ⬝ᵥ ν).toNat else 0, fun i p => ?_, fun i p => ?_, by rw [Finset.sum_ite_mem, Finset.univ_inter]⟩
    · obtain ⟨p, p'⟩ := (hs i).1 p
      simp only [if_pos ((ht i).2 p)]; omega
    · have : H.wt i ∈ Λ → ¬(0 : ℤ) < H.wt i ⬝ᵥ ν := fun a b => p ((hs i).2 ⟨a, b⟩)
      by_cases f : i ∈ t
      · have := this ((ht i).1 f)
        simp only [if_pos f]; omega
      · simp only [if_neg f]
  rw [starIdentity_2]
  have comapIffValuation : ∀ {k : ℕ} {z : ℤ}, (k : ℤ) = z → (ϖ ^ z).1 = ϖ.1 ^ k := fun h => by rw [← h, _root_.zpow_natCast, Units.val_pow_eq_pow_val]
  let submoduleInProof_39 : (Fin n → ℕ) → Type := fun e => ∀ i, subsemiringMvPolynomial O ϖ ρ (e i)
  have cBImpl : ∀ e, Nat.card (submoduleInProof_39 e) = q ^ ∑ i, e i := fun e => by
    rw [Nat.card_pi, ← Finset.prod_pow_eq_pow_sum]; exact Finset.prod_congr rfl fun i _ => by rw [cardIdentity_108 d τ, hq]
  haveI specInProof_3 : ∀ e, Finite (submoduleInProof_39 e) := fun e => Nat.finite_of_card_ne_zero (by rw [cBImpl]; positivity)
  let cs : FlipCondition n K → Set (FlipCondition n K) := fun g => (g * ·) '' G H Λ O.toSubring
  let matrixInProof_953 : submoduleInProof_39 e → Set (FlipCondition n K) := fun ξ => cs (H.finrankEqSubmodule ν ϖ * F H s fun i => (ξ i).1)
  let ψ : submoduleInProof_39 e ⊕ (Σ p : (Fin n → Fin n) × {i // i ∈ s}, submoduleInProof_39 (e - Pi.single p.2.1 1)) → Set (FlipCondition n K) := Sum.elim matrixInProof_953 fun p =>
    cs (O.toSubring.subtype.mapMatrix (r p.1.1) * (H.finrankEqSubmodule ν ϖ * F H s fun i => (p.2 i).1))
  generalize hS : {S : Set (FlipCondition n K) | ∃ k ∈ G H Λ O.toSubring, S = (k * H.finrankEqSubmodule ν ϖ * ·) '' G H Λ O.toSubring} = 𝒮
  have sub : 𝒮 ⊆ ψ '' Set.univ := by
    rw [← hS]
    rintro _ ⟨k, hk, rfl⟩
    obtain ⟨M, p, rfl⟩ := gEqSubtype γ'.two hk
    obtain ⟨μ, u, hu, y, hy, f⟩ := γ'.oneLeValuation r1 r2 ν p
    obtain ⟨a, a1, a2, a3, a4Impl, ackBound_2⟩ := γ'.cNePolynomial (isUnitMemMaximalIdeal d).mem (isUnitMemMaximalIdeal d).isUnitIffEval (isUnitMemMaximalIdeal d).evalLePow (b Λ) τ nd hs hu hy
    have ackBound_3 : ∀ i, ϖ.1 ^ e i * a i ∈ O.toSubring := fun i => by
      by_cases z : i ∈ s
      · rw [← comapIffValuation (e1 i z)]; exact a3 i
      · rw [a1 i z, mul_zero]; exact zero_mem _
    rcases f with rfl | ⟨f, i, i1Impl, i2Impl, rfl⟩
    · exact ⟨.inl fun i => ⟨a i, a2 i, ackBound_3 i⟩, trivial, ((submoduleEqIntegralBound γ).2 ackBound_2).symm⟩
    refine ⟨.inr ⟨(f, ⟨i, (hs i).2 i1Impl⟩), fun j => ⟨a j, a2 j, ?_⟩⟩, trivial, ((submoduleEqIntegralBound γ).2 ?_).symm⟩
    · show ϖ.1 ^ (e j - (Pi.single i 1 : Fin n → ℕ) j) * a j ∈ _
      by_cases z : j = i
      · rw [z, Pi.single_eq_same, ← comapIffValuation (z := -1 + H.wt i ⬝ᵥ ν) (by have := e1 i ((hs i).2 i1Impl); have := i1Impl.2; omega)]
        exact a4Impl i i2Impl
      · rw [Pi.single_eq_of_ne z]; exact ackBound_3 j
    · rw [map_mul, mul_assoc]; exact ackBound_2.mul _
  have fin := (Set.finite_univ.image ψ).subset sub
  have z0 : ∀ (ξ : submoduleInProof_39 e) i, i ∉ s → (ξ i).1 = 0 := fun ξ i p => valueEqZero_701 τ (e2 i p) _
  refine ⟨𝒮.ncard, fin.cast_ncard_eq.symm, ?_, ?_⟩
  · rw [← cBImpl, ← Set.ncard_univ]
    refine Set.ncard_le_ncard_of_injOn matrixInProof_953 (fun ξ _ => hS ▸ ⟨_, lamMemPow (s := s) (a := fun i => (ϖ ^ (H.wt i ⬝ᵥ ν)).1 * (ξ i).1) fun i p =>
      leSupRightMvPolynomialMem (vNeZero ((hs i).1 p)) ((hs i).1 p).1 (by rw [comapIffValuation (e1 i p)]; exact (ξ i).2.2), congrArg cs (mulEqPow_21 _ _ _ _)⟩) (fun ξ _ finiteIndexInProof _ f => ?_) fin
    have := ((submoduleEqIntegralBound γ).1 f).mul (H.finrankEqSubmodule (-ν) ϖ)
    rw [← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 (powIdentity_13 ν ϖ), one_mul, one_mul] at this
    exact funext fun i => Subtype.ext (congrFun (bEqA_2 γ nd hs τ γ'.toTwoFamGenSymData (z0 finiteIndexInProof) (z0 ξ) (fun i => (finiteIndexInProof i).2.1) (fun i => (ξ i).2.1) this) i)
  · have h1 := (Set.ncard_le_ncard sub (Set.finite_univ.image ψ)).trans (Set.ncard_image_le Set.finite_univ)
    rw [Set.ncard_univ, Nat.card_sum, Nat.card_sigma, cBImpl] at h1
    have h2 : ∀ p : (Fin n → Fin n) × {i // i ∈ s}, q * Nat.card (submoduleInProof_39 (e - Pi.single p.2.1 1)) = q ^ ∑ i, e i := fun p => by
      rw [cBImpl, ← pow_succ']
      congr 1
      rw [show 1 = ∑ j, (Pi.single p.2.1 1 : Fin n → ℕ) j by simp, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have := e1 _ p.2.2
      have := ((hs _).1 p.2.2).2
      by_cases z : j = p.2.1
      · simp [z]; omega
      · simp [z]
    have h3 : Fintype.card ((Fin n → Fin n) × {i // i ∈ s}) ≤ n ^ n * n := by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
      exact Nat.mul_le_mul_left _ ((Fintype.card_subtype_le _).trans_eq (Fintype.card_fin n))
    refine (Nat.mul_le_mul_left q h1).trans ?_
    rw [mul_add, Finset.mul_sum, Finset.sum_congr rfl fun p _ => h2 p, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
theorem submonoidValuePos (h : ForAllDataValuationSubringCondition_3) : BinaryPolynomialTopCondition := fun n l H σ => by
  obtain ⟨c, -, h⟩ := h n l H σ
  refine ⟨c + 1, by omega, fun Λ K _ O ϖ q d ⟨b, b1Impl, b2Impl⟩ q0 hq ν t ht => ?_⟩
  obtain ⟨m, p1, p2, p3Impl⟩ := h Λ K O ϖ q d ⟨b * (c + 1 : ℕ), mul_mem b1Impl (natCast_mem _ _), by
    rw [← b2Impl, Nat.factorial_succ, Nat.cast_mul, mul_assoc]⟩ q0 hq ν t ht
  refine ⟨m, p1, p2, Nat.le_of_mul_le_mul_left (p3Impl.trans ?_) q0⟩
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (by nlinarith)

end PureShimura.ChevalleyGroups.Decompositions
