module
public import P.ThetaIntegralModels.JacobianMinorPatches.BasisDerivationCondition

public section

namespace Arithmetic.AbelianHeights.PDerivationLifts

open MvPolynomial

variable {R K C : Type} [CommRing R] [CommRing K] [Algebra R K]

section Fractions

private lemma aevalIdentity_79 {G : MvPolynomial C R} {d : ℕ}
    (hG : G.IsHomogeneous d) (t : K) (y : C → K) :
    aeval (fun a => t * y a) G = t ^ d * aeval y G := by
  conv_lhs => rw [G.as_sum]
  conv_rhs => rw [G.as_sum]
  simp only [map_sum, aeval_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [hG.degree_eq_sum_deg_support hs, ← Finset.prod_pow_eq_pow_sum]
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib]
  ring

private lemma aevalMembership_39 (x : C → Kˣ) (c : C) {G : MvPolynomial C R}
    {d : ℕ} (hG : G.IsHomogeneous d) :
    (((x c)⁻¹ : Kˣ) : K) ^ d * aeval (fun a => (x a : K)) G ∈ subalgebraInProof_24 R x c := by
  rw [← aevalIdentity_79 hG, subalgebraInProof_24, Algebra.adjoin_range_eq_range_aeval]
  refine (AlgHom.mem_range _).2 ⟨G, ?_⟩
  congr 2
  funext a
  rw [Units.val_mul, mul_comm]

private def subalgebraInProof_227 (x : C → Kˣ) (D : MvPolynomial C R) {e : ℕ}
    (hD : D.IsHomogeneous e) : Subalgebra R K where
  carrier := {v | ∃ (N : ℕ) (G : MvPolynomial C R), G.IsHomogeneous (e * N) ∧
    aeval (fun a => (x a : K)) G = aeval (fun a => (x a : K)) D ^ N * v}
  mul_mem' := by
    rintro _ _ ⟨N, G, hG, hvImpl⟩ ⟨N', G', hG', hv'⟩
    exact ⟨N + N', G * G', by rw [mul_add]; exact hG.mul hG', by rw [map_mul, hvImpl, hv']; ring⟩
  add_mem' := by
    rintro _ _ ⟨N, G, hG, hvImpl⟩ ⟨N', G', hG', hv'⟩
    refine ⟨N + N', G * D ^ N' + D ^ N * G', ?_, ?_⟩
    · rw [mul_add]
      exact (hG.mul (hD.pow N')).add ((hD.pow N).mul hG')
    · simp only [map_add, map_mul, map_pow, hvImpl, hv']
      ring
  algebraMap_mem' r := ⟨0, MvPolynomial.C r, by simpa using isHomogeneous_C _ r, by simp⟩

private lemma isHomogeneousEqAeval_4 {x : C → Kˣ} {D : MvPolynomial C R} {e : ℕ}
    {hD : D.IsHomogeneous e} {v : K} (hvImpl : v ∈ subalgebraInProof_227 x D hD) :
    ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → ∃ G : MvPolynomial C R, G.IsHomogeneous (e * N) ∧
      aeval (fun a => (x a : K)) G = aeval (fun a => (x a : K)) D ^ N * v := by
  obtain ⟨N₀, G, hG, hEqInProof_36⟩ := hvImpl
  refine ⟨N₀, fun N hN => ⟨G * D ^ (N - N₀), ?_, ?_⟩⟩
  · have := hG.mul (hD.pow (N - N₀))
    rwa [← mul_add, Nat.add_sub_cancel' hN] at this
  · rw [map_mul, map_pow, hEqInProof_36, mul_right_comm, ← pow_add, Nat.add_sub_cancel' hN]

private lemma subalgebraBound_26 (x : C → Kˣ) (c c' : C) :
    subalgebraInProof_24 R x c ⊔ subalgebraInProof_24 R x c' ≤
      subalgebraInProof_227 x (X c * X c') ((isHomogeneous_X R c).mul (isHomogeneous_X R c')) := by
  refine sup_le (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_) <;> rintro _ ⟨a, rfl⟩
  · refine ⟨1, X a * X c', (isHomogeneous_X R a).mul (isHomogeneous_X R c'), ?_⟩
    simp only [map_mul, aeval_X, pow_one, Units.val_mul]
    linear_combination (-((x a : K) * x c')) * Units.mul_inv (x c)
  · refine ⟨1, X c * X a, (isHomogeneous_X R c).mul (isHomogeneous_X R a), ?_⟩
    simp only [map_mul, aeval_X, pow_one, Units.val_mul]
    linear_combination (-((x c : K) * x a)) * Units.mul_inv (x c')

end Fractions

section powMulLeft

variable [LinearOrder C]

private lemma filterEqSub_2 {M : Type*} [AddCommGroup M] (g : C → Finset C → M) {a b : C}
    (hab : a < b) :
    ∑ j ∈ ({a, b} : Finset C), (-1 : ℤ) ^ (({a, b} : Finset C).filter (· < j)).card •
      g j (({a, b} : Finset C).erase j) = g a {b} - g b {a} := by
  rw [Finset.sum_pair hab.ne]
  simp [Finset.filter_insert, Finset.filter_singleton, hab, hab.not_gt, hab.ne,
    Finset.erase_insert_of_ne hab.ne, Finset.erase_insert_eq_erase, sub_eq_add_neg]

private lemma filterCardEqSub {M : Type*} [AddCommGroup M] (h : C → M) {a b : C}
    (hab : a < b) : UniformCechExactness.filterCard_2 (fun I : Finset C => ∑ i ∈ I, h i) {a, b} = h b - h a := by
  rw [UniformCechExactness.filterCard_2, filterEqSub_2 (fun _ I => ∑ i ∈ I, h i) hab]
  simp

private lemma sumMembership_87 (x : C → Kˣ) {h : C → K}
    (hh : ∀ c c', h c - h c' ∈ subalgebraInProof_24 R x c ⊔ subalgebraInProof_24 R x c') {a b : C} (hab : a ≠ b) :
    UniformCechExactness.filterCard_2 (fun I : Finset C => ∑ i ∈ I, h i) {a, b} ∈
      subalgebraInProof_24 R x a ⊔ subalgebraInProof_24 R x b := by
  rcases hab.lt_or_gt with hlt | hgt
  · rw [filterCardEqSub h hlt, sup_comm]
    exact hh b a
  · rw [Finset.pair_comm, filterCardEqSub h hgt]
    exact hh a b

private lemma eraseEqFilter {J : Finset C} {j : C} (hj : j ∈ J) (k : C) :
    ((J.erase j).filter (· < k)).card + (if j < k then 1 else 0) = (J.filter (· < k)).card := by
  rw [Finset.filter_erase]
  split_ifs with h
  · exact Finset.card_erase_add_one (Finset.mem_filter.2 ⟨hj, h⟩)
  · rw [Finset.erase_eq_of_notMem (by simp [h]), add_zero]

private lemma filterIdentity_19 {J : Finset C} {j k : C} (hj : j ∈ J) (hk : k ∈ J) (hjk : j ≠ k) :
    (-1 : ℤ) ^ (J.filter (· < j)).card * (-1) ^ ((J.erase j).filter (· < k)).card =
      -((-1) ^ (J.filter (· < k)).card * (-1) ^ ((J.erase k).filter (· < j)).card) := by
  rw [← eraseEqFilter hk j, ← eraseEqFilter hj k]
  rcases hjk.lt_or_gt with h | h <;> simp [h, h.not_gt, pow_add] <;> ring

private lemma valueEqZero_1419 {M : Type*} [AddCommGroup M] (c : Finset C → M) (J : Finset C) :
    UniformCechExactness.filterCard_2 (UniformCechExactness.filterCard_2 c) J = 0 := by
  simp only [UniformCechExactness.filterCard_2, Finset.smul_sum, smul_smul]
  rw [Finset.sum_sigma']
  refine Finset.sum_involution (fun x _ => ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨j, k⟩ hx
    obtain ⟨hj, hkj, hk⟩ : j ∈ J ∧ k ≠ j ∧ k ∈ J := by simpa using hx
    dsimp only
    rw [filterIdentity_19 hj hk hkj.symm, neg_smul, Finset.erase_right_comm, neg_add_cancel]
  · rintro ⟨j, k⟩ hx _ h
    obtain ⟨-, hkj, -⟩ : j ∈ J ∧ k ≠ j ∧ k ∈ J := by simpa using hx
    exact hkj (congrArg Sigma.fst h)
  · rintro ⟨j, k⟩ hx
    obtain ⟨hj, hkj, hk⟩ : j ∈ J ∧ k ≠ j ∧ k ∈ J := by simpa using hx
    simpa using ⟨hk, hkj.symm, hj⟩
  · intro _ _
    rfl

end powMulLeft

section Quotient

variable {𝔞 : Ideal (MvPolynomial C R)}

private lemma linearMapIffMvPolynomial_2 {m : ℕ} {v : MvPolynomial C R ⧸ 𝔞} :
    v ∈ LinearMap.range ((Ideal.Quotient.mkₐ R 𝔞).toLinearMap ∘ₗ
      (homogeneousSubmodule C R m).subtype) ↔
      ∃ F : MvPolynomial C R, F.IsHomogeneous m ∧ Ideal.Quotient.mk 𝔞 F = v := by
  constructor
  · rintro ⟨⟨F, hF⟩, rfl⟩
    exact ⟨F, (mem_homogeneousSubmodule _ _).1 hF, rfl⟩
  · rintro ⟨F, hF, rfl⟩
    exact ⟨⟨F, (mem_homogeneousSubmodule _ _).2 hF⟩, rfl⟩

variable [LinearOrder C]

private lemma linearMapIdentity_20 (J : Finset C) :
    UniformCechExactness.endInProof_7 (fun c => LinearMap.mulLeft R (Ideal.Quotient.mk 𝔞 (X c))) J =
      LinearMap.mulLeft R (Ideal.Quotient.mk 𝔞 (∏ j ∈ J, X j)) := by
  have hl : ∀ l : List C,
      (l.map fun c => LinearMap.mulLeft R (Ideal.Quotient.mk 𝔞 (X c))).prod =
        LinearMap.mulLeft R (Ideal.Quotient.mk 𝔞 (l.map (X : C → MvPolynomial C R)).prod) := by
    intro l
    induction l with
    | nil => simp [LinearMap.mulLeft_one, Module.End.one_eq_id]
    | cons a l ih => simp [ih, LinearMap.mulLeft_mul, Module.End.mul_eq_comp]
  rw [UniformCechExactness.endInProof_7, hl, ← List.prod_toFinset _ (J.sort_nodup _), Finset.sort_toFinset]

private lemma filterCardEqFilter (ev : (MvPolynomial C R ⧸ 𝔞) →ₐ[R] K) (N : ℕ)
    (c : Finset C → MvPolynomial C R ⧸ 𝔞) (J : Finset C) :
    ev (UniformCechExactness.filterCard (fun a => LinearMap.mulLeft R (Ideal.Quotient.mk 𝔞 (X a))) N c J) =
      ∑ j ∈ J, (-1 : ℤ) ^ (J.filter (· < j)).card •
        (ev (Ideal.Quotient.mk 𝔞 (X j)) ^ N * ev (c (J.erase j))) := by
  simp [UniformCechExactness.filterCard, LinearMap.pow_mulLeft]

private lemma filterCardEqIdeal_2 (ev : (MvPolynomial C R ⧸ 𝔞) →ₐ[R] K) (N : ℕ)
    (c : Finset C → MvPolynomial C R ⧸ 𝔞) {a b : C} (hab : a < b) :
    ev (UniformCechExactness.filterCard (fun a => LinearMap.mulLeft R (Ideal.Quotient.mk 𝔞 (X a))) N c {a, b}) =
      ev (Ideal.Quotient.mk 𝔞 (X a)) ^ N * ev (c {b}) -
        ev (Ideal.Quotient.mk 𝔞 (X b)) ^ N * ev (c {a}) := by
  rw [filterCardEqFilter]
  exact filterEqSub_2 (fun j I => ev (Ideal.Quotient.mk 𝔞 (X j)) ^ N * ev (c I)) hab

private lemma isHomogeneousEqFilterCard {d q N : ℕ} {c : Finset C → MvPolynomial C R ⧸ 𝔞}
    (hc : ∀ I : Finset C, I.card = q →
      ∃ F : MvPolynomial C R, F.IsHomogeneous d ∧ Ideal.Quotient.mk 𝔞 F = c I)
    {J : Finset C} (hJImpl : J.card = q + 1) :
    ∃ F : MvPolynomial C R, F.IsHomogeneous (N + d) ∧ Ideal.Quotient.mk 𝔞 F =
      UniformCechExactness.filterCard (fun a => LinearMap.mulLeft R (Ideal.Quotient.mk 𝔞 (X a))) N c J := by
  choose! F hF using hc
  have hcard : ∀ j ∈ J, (J.erase j).card = q := fun j hj => by
    rw [Finset.card_erase_of_mem hj, hJImpl, Nat.add_sub_cancel]
  refine ⟨∑ j ∈ J, (-1 : ℤ) ^ (J.filter (· < j)).card • (X j ^ N * F (J.erase j)), ?_, ?_⟩
  · refine (mem_homogeneousSubmodule _ _).1 (Submodule.sum_mem _ fun j hj => zsmul_mem ?_ _)
    exact (mem_homogeneousSubmodule _ _).2 ((isHomogeneous_X_pow j N).mul (hF _ (hcard j hj)).1)
  · simp only [map_sum, map_zsmul, map_mul, map_pow, UniformCechExactness.filterCard, LinearMap.pow_mulLeft,
      LinearMap.mulLeft_apply]
    exact Finset.sum_congr rfl fun j hj => by rw [(hF _ (hcard j hj)).2]

private lemma linearMapEqZero {x : C → Kˣ} (hx : IdealMvPolynomialAevalEqZeroLinear 𝔞 x) {d : ℕ}
    {F : MvPolynomial C R} (hF : F.IsHomogeneous d) (h0 : aeval (fun a => (x a : K)) F = 0)
    {J : Finset C} {j : C} (hj : j ∈ J) : ∃ N' : ℕ,
      (UniformCechExactness.endInProof_7 (fun a => LinearMap.mulLeft R (Ideal.Quotient.mk 𝔞 (X a))) J ^ N')
        (Ideal.Quotient.mk 𝔞 F) = 0 := by
  obtain ⟨N', hN'⟩ := hx.castRingHomMemIdeal d F hF h0 j
  refine ⟨N', ?_⟩
  rw [linearMapIdentity_20, LinearMap.pow_mulLeft, LinearMap.mulLeft_apply, ← map_pow, ← map_mul,
    Ideal.Quotient.eq_zero_iff_mem, ← Finset.mul_prod_erase J X hj, mul_pow, mul_right_comm]
  exact Ideal.mul_mem_right _ _ hN'

end Quotient

theorem cardMvPolynomial_3 : LinearOrderIdealCondition_2 := by
  classical
  intro R K C _ _ _ _ _ 𝔞 x o n hx hxo hvan h hh
  have pairInProof_27 : ∀ I : Finset C, ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → I.card = 2 →
      ∃ G : MvPolynomial C R, G.IsHomogeneous (2 * N) ∧ aeval (fun a => (x a : K)) G =
        (∏ i ∈ I, (x i : K)) ^ N * UniformCechExactness.filterCard_2 (fun I => ∑ i ∈ I, h i) I := by
    intro I
    by_cases hI : I.card = 2
    · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hI
      obtain ⟨N₀, hN₀⟩ := isHomogeneousEqAeval_4
        (subalgebraBound_26 x a b (sumMembership_87 x hh hab))
      refine ⟨N₀, fun N hN _ => ?_⟩
      obtain ⟨G, hG, hEqInProof_36⟩ := hN₀ N hN
      refine ⟨G, hG, ?_⟩
      rw [hEqInProof_36, Finset.prod_pair hab]
      simp
    · exact ⟨0, fun _ _ h2 => absurd h2 hI⟩
  choose N₀ hN₀ using pairInProof_27
  set N := Finset.univ.sup N₀
  have hG : ∀ I : Finset C, ∃ G : MvPolynomial C R, I.card = 2 → G.IsHomogeneous (2 * N) ∧
      aeval (fun a => (x a : K)) G =
        (∏ i ∈ I, (x i : K)) ^ N * UniformCechExactness.filterCard_2 (fun I => ∑ i ∈ I, h i) I := by
    intro I
    by_cases hI : I.card = 2
    · obtain ⟨G, hG⟩ := hN₀ I N (Finset.le_sup (Finset.mem_univ I)) hI
      exact ⟨G, fun _ => hG⟩
    · exact ⟨0, fun h2 => absurd h2 hI⟩
  choose G hG using hG
  set ev := Ideal.Quotient.liftₐ 𝔞 (aeval fun a => (x a : K)) hx.aeval_eq_zero
  have logHeightLeFinrank : ∀ F, ev (Ideal.Quotient.mk 𝔞 F) = aeval (fun a => (x a : K)) F := fun _ => rfl
  have hIdealIdentity_4 : ∀ I : Finset C, I.card = 2 → ev (Ideal.Quotient.mk 𝔞 (X o ^ n * G I)) =
      (∏ i ∈ I, (x i : K)) ^ N * UniformCechExactness.filterCard_2 (fun I => ∑ i ∈ I, h i) I := by
    intro I hI
    rw [logHeightLeFinrank, map_mul, (hG I hI).2, map_pow, aeval_X, hxo, Units.val_one, one_pow, one_mul]
  obtain ⟨N', b, hb, hbkImpl⟩ := hvan N (fun I => Ideal.Quotient.mk 𝔞 (X o ^ n * G I))
    (fun I hI => linearMapIffMvPolynomial_2.2 ⟨_, (isHomogeneous_X_pow o n).mul (hG I hI).1, rfl⟩) <| by
    intro J hJImpl
    obtain ⟨F, hF, iteratedDerivInProof_2⟩ := isHomogeneousEqFilterCard (N := N)
      (fun I hI => ⟨_, (isHomogeneous_X_pow o n).mul (hG I hI).1, rfl⟩) hJImpl
    obtain ⟨j₀, hMulLeAdd⟩ : J.Nonempty := Finset.card_pos.1 (by omega)
    rw [← iteratedDerivInProof_2]
    refine linearMapEqZero hx hF ?_ hMulLeAdd
    rw [← logHeightLeFinrank, iteratedDerivInProof_2, filterCardEqFilter]
    calc _ = ∑ j ∈ J, (-1 : ℤ) ^ (J.filter (· < j)).card • ((∏ i ∈ J, (x i : K)) ^ N *
          UniformCechExactness.filterCard_2 (fun I => ∑ i ∈ I, h i) (J.erase j)) :=
          Finset.sum_congr rfl fun j hj => by
            rw [hIdealIdentity_4 _ (by rw [Finset.card_erase_of_mem hj, hJImpl]), logHeightLeFinrank, aeval_X, ← mul_assoc,
              ← mul_pow, Finset.mul_prod_erase J (fun i => (x i : K)) hj]
      _ = 0 := by
        simp_rw [← mul_smul_comm, ← Finset.mul_sum]
        rw [← UniformCechExactness.filterCard_2, valueEqZero_1419, mul_zero]
  set k : C → K := fun c => ev (b {c}) * (((x c)⁻¹ : Kˣ) : K) ^ (N + N') with hk
  have hrel : ∀ a c : C, a < c → h a - k a = h c - k c := by
    intro a c hac
    have hE := congrArg ev (hbkImpl {a, c} (Finset.card_pair hac.ne))
    rw [linearMapIdentity_20, LinearMap.pow_mulLeft, LinearMap.mulLeft_apply, map_mul,
      hIdealIdentity_4 _ (Finset.card_pair hac.ne), map_pow, logHeightLeFinrank, map_prod, filterCardEqIdeal_2 ev _ _ hac,
      filterCardEqSub h hac, logHeightLeFinrank, logHeightLeFinrank] at hE
    simp only [aeval_X, Finset.prod_pair hac.ne] at hE
    have hu : (x a : K) ^ (N + N') * (((x a)⁻¹ : Kˣ) : K) ^ (N + N') = 1 := by
      rw [← mul_pow, Units.mul_inv, one_pow]
    have hw : (x c : K) ^ (N + N') * (((x c)⁻¹ : Kˣ) : K) ^ (N + N') = 1 := by
      rw [← mul_pow, Units.mul_inv, one_pow]
    simp only [hk]
    linear_combination (-((((x a)⁻¹ : Kˣ) : K) ^ (N + N') * (((x c)⁻¹ : Kˣ) : K) ^ (N + N'))) * hE +
      (-((x c : K) ^ (N + N') * (((x c)⁻¹ : Kˣ) : K) ^ (N + N')) * (h a - h c) -
        (((x c)⁻¹ : Kˣ) : K) ^ (N + N') * ev (b {c})) * hu +
      (-(h a - h c) + (((x a)⁻¹ : Kˣ) : K) ^ (N + N') * ev (b {a})) * hw
  have hEvalIdentity_2 : ∀ a c : C, h a - k a = h c - k c := fun a c => by
    rcases lt_trichotomy a c with hac | rfl | hca
    · exact hrel a c hac
    · rfl
    · exact (hrel c a hca).symm
  refine ⟨h o - k o, fun c => ?_⟩
  obtain ⟨F, hF, modelInProof_49⟩ := linearMapIffMvPolynomial_2.1 (hb {c} (by rw [Finset.card_singleton]))
  rw [Finset.card_singleton, one_mul] at hF
  convert aevalMembership_39 x c hF using 1
  rw [show h c - (h o - k o) = k c by linear_combination hEvalIdentity_2 c o, hk, ← logHeightLeFinrank, modelInProof_49, pow_add]
  ring

end Arithmetic.AbelianHeights.PDerivationLifts
