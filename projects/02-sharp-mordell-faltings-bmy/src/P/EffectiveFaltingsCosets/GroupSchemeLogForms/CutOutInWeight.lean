module
public import P.EffectiveFaltingsCosets.GroupSchemeLogForms.Index
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open Module MvPolynomial TrivSqZeroExt
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

private theorem aevalEqAlgebraMap_2 {σ : Type} [Fintype σ] {R : Type} [CommRing R] [Algebra k R]
    {q : MvPolynomial σ k} {n : ℕ} (hq : q.IsHomogeneous n) (a : R) (z : σ → R) :
    aeval (fun l => a * z l) q = a ^ n * aeval z q := by
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hn : ∑ i, d i = n := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    exact hq (mem_support_iff.mp hd)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hn]
  ring

private def mvPolynomialInProof_193 {σ τ : Type} (c : τ) (w : σ → τ) (p : MvPolynomial σ k) : MvPolynomial τ k :=
  ∑ n ∈ Finset.range (p.totalDegree + 1), X c ^ (p.totalDegree - n) * rename w (homogeneousComponent n p)

private theorem mvPolynomialTotalDegree_2 {σ τ : Type} (c : τ) (w : σ → τ) (p : MvPolynomial σ k) :
    (mvPolynomialInProof_193 c w p).IsHomogeneous p.totalDegree := by
  refine IsHomogeneous.sum _ _ _ fun n hn => ?_
  have hn' : n ≤ p.totalDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  have h := (isHomogeneous_X_pow (R := k) c (p.totalDegree - n)).mul
    ((homogeneousComponent_isHomogeneous n p).rename_isHomogeneous (f := w))
  rwa [Nat.sub_add_cancel hn'] at h

private theorem aevalEqTotalDegree {σ τ : Type} [Fintype σ] {R : Type} [CommRing R] [Algebra k R] (c : τ)
    (w : σ → τ) (p : MvPolynomial σ k) (y : τ → R) (a : R) (z : σ → R) (hw : ∀ l, y (w l) = a * z l)
    (hc : y c = a) : aeval y (mvPolynomialInProof_193 c w p) = a ^ p.totalDegree * aeval z p := by
  have hz : aeval z p = ∑ n ∈ Finset.range (p.totalDegree + 1), aeval z (homogeneousComponent n p) := by
    conv_lhs => rw [← sum_homogeneousComponent p]
    rw [map_sum]
  rw [hz, Finset.mul_sum, mvPolynomialInProof_193, map_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn' : n ≤ p.totalDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  rw [map_mul, map_pow, aeval_X, hc, aeval_rename, show y ∘ w = fun l => a * z l from funext hw,
    aevalEqAlgebraMap_2 (homogeneousComponent_isHomogeneous n p), ← mul_assoc, ← pow_add,
    Nat.sub_add_cancel hn']

private theorem aevalEqZero_205 (ρ : ι → MvPolynomial (Fin (r + 1)) k) :
    ∃ S : Finset (MvPolynomial (Fin (r + 1)) k), ↑S ⊆ Set.range ρ ∧
      ∀ (R : Type) [CommRing R] [Algebra k R] (x : Fin (r + 1) → R), (∀ q ∈ S, aeval x q = 0) →
        ∀ i, aeval x (ρ i) = 0 := by
  classical
  obtain ⟨S, hS, hspanImpl⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (Set.range ρ)).1
    (IsNoetherian.noetherian (Submodule.span (MvPolynomial (Fin (r + 1)) k) (Set.range ρ)))
  refine ⟨S, hS, fun R _ _ x hx i => ?_⟩
  have hle : Submodule.span (MvPolynomial (Fin (r + 1)) k) (↑S : Set (MvPolynomial (Fin (r + 1)) k)) ≤
      RingHom.ker (aeval x : MvPolynomial (Fin (r + 1)) k →ₐ[k] R) :=
    Submodule.span_le.2 fun q hq => hx q hq
  exact hle (hspanImpl ▸ Submodule.subset_span ⟨i, rfl⟩)

namespace GroupMapIdProjData
variable {T : MvPolynomialGroupMapIdDualNumberData ρ} {t : ℕ} {E : GroupMapIdProjData T t}

private def mvPolynomialInProof_1010 (k : Type) [Field k] {r t : ℕ} (c : CardCarrier r t) : MvPolynomial (Fin (cardCardCarrier r t + 1)) k :=
  X ((index r t).symm c)

private theorem indexEqAeval (D : E.ModelDerivationCondition) (b : Fin (r + 1)) {R : Type} [CommRing R] [Algebra k R]
    (x : Fin (r + 1) → R) (u : Fin t → Rˣ) (b'' l : Fin (r + 1)) (ε : Option (Fin t × Bool)) :
    D.imLmEqReLm b x u ((index r t).symm (b'', l, ε)) = x l * aeval x (D.H b b'' ε) * secInProof u ε := by
  simp [ModelDerivationCondition.imLmEqReLm]

private theorem aevalIdentity_448 (D : E.ModelDerivationCondition) (b : Fin (r + 1)) {R : Type} [CommRing R] [Algebra k R]
    (x : Fin (r + 1) → R) (u : Fin t → Rˣ) (b'' l : Fin (r + 1)) (ε : Option (Fin t × Bool)) :
    aeval (D.imLmEqReLm b x u) (mvPolynomialInProof_1010 k (b'', l, ε)) = x l * aeval x (D.H b b'' ε) * secInProof u ε := by
  simp [mvPolynomialInProof_1010, ModelDerivationCondition.imLmEqReLm]

private theorem aevalEqB (D : E.ModelDerivationCondition) (b : Fin (r + 1)) {R : Type} [CommRing R] [Algebra k R]
    (x : Fin (r + 1) → R) (u : Fin t → Rˣ) (b'' l : Fin (r + 1)) :
    aeval (D.imLmEqReLm b x u) (mvPolynomialInProof_1010 k (b'', l, none)) = x l * x b'' ^ D.N := by
  rw [aevalIdentity_448, D.hMvPolynomialIdentity, map_pow, aeval_X, secEqOne, mul_one]

private def mvPolynomialInProof_271 (k : Type) [Field k] {r t : ℕ} (b' : Fin (r + 1)) (j : Fin t) :
    MvPolynomial (Fin (cardCardCarrier r t + 1)) k :=
  mvPolynomialInProof_1010 k (b', b', some (j, true)) * mvPolynomialInProof_1010 k (b', b', some (j, false)) - mvPolynomialInProof_1010 k (b', b', none) ^ 2

private def mvPolynomialInProof_686 (D : E.ModelDerivationCondition) (b' b'' l : Fin (r + 1)) (ε : Option (Fin t × Bool)) :
    MvPolynomial (Fin (cardCardCarrier r t + 1)) k :=
  mvPolynomialInProof_1010 k (b'', l, ε) * mvPolynomialInProof_1010 k (b', b', none) ^ ((D.H b' b'' ε).totalDegree + 1) -
    mvPolynomialInProof_1010 k (b', l, none) *
      mvPolynomialInProof_193 ((index r t).symm (b', b', none)) (fun l' => (index r t).symm (b', l', none)) (D.H b' b'' ε) *
      mvPolynomialInProof_1010 k (b', b', ε)

private def mvPolynomialInProof_1008 (k : Type) [Field k] {r t : ℕ} (b : Fin (r + 1)) (q : MvPolynomial (Fin (r + 1)) k) :
    MvPolynomial (Fin (cardCardCarrier r t + 1)) k :=
  rename (fun l => (index r t).symm (b, l, none)) q

private theorem bEqOne_3 (hT : ∀ j, T.CommGroupTopologicalSpaceOpenData j) (D : E.ModelDerivationCondition) {R : Type} [CommRing R]
    [Algebra k R] {b b' : Fin (r + 1)} {x : Fin (r + 1) → R} {v : R} (hb : x b = 1)
    (hx : ∀ i, aeval x (ρ i) = 0) (hvImpl : v * x b' = 1) :
    ∃ s : Fin t → Rˣ, (∀ b'' ε, aeval x (D.H b b'' ε) = x b' ^ D.N * aeval (v • x) (D.H b' b'' ε) * secInProof s ε) ∧
      ∀ ε, aeval (v • x) (D.H b' b' ε) = 1 := by
  obtain ⟨Q, hQ⟩ := T.existsRelativeInequalityAt (hT b) hb hx
  have hQ' := T.smul (hT b') hQ hvImpl
  have h1 : E.proj (D.sec b R ⟨x, T.relativeInequalityAtIff hQ⟩) = Q := T.ext (D.relativeInequalityAtProj b R _) hQ
  have h2 : E.proj (D.sec b' R ⟨v • x, T.relativeInequalityAtIff hQ'⟩) = Q := T.ext (D.relativeInequalityAtProj b' R _) hQ'
  obtain ⟨w, hw⟩ := (E.exact (D.sec b R ⟨x, T.relativeInequalityAtIff hQ⟩ - D.sec b' R ⟨v • x, T.relativeInequalityAtIff hQ'⟩)).1
    (by rw [map_sub, h1, h2, sub_self])
  exact ⟨w.toMul, fun b'' ε => D.finiteIndexInProof_4 b b' R Q x (v • x) hQ hQ' w.toMul hw.symm b'' ε,
    fun ε => D.relativeInequalityAt_5 b' R Q _ hQ' ε⟩

private theorem aevalEqZero_181 (hT : ∀ j, T.CommGroupTopologicalSpaceOpenData j) (D : E.ModelDerivationCondition) {R : Type} [CommRing R] [Algebra k R]
    {b b' : Fin (r + 1)} {x : Fin (r + 1) → R} (u : Fin t → Rˣ) {v : R} (j : Fin t) (hb : x b = 1)
    (hx : ∀ i, aeval x (ρ i) = 0) (hvImpl : v * x b' = 1) : aeval (D.imLmEqReLm b x u) (mvPolynomialInProof_271 k b' j) = 0 := by
  obtain ⟨s, hs, hself⟩ := bEqOne_3 hT D hb hx hvImpl
  have hu : secInProof u (some (j, true)) * secInProof u (some (j, false)) = 1 := by simp [secInProof]
  have hs1 : secInProof s (some (j, true)) * secInProof s (some (j, false)) = 1 := by simp [secInProof]
  simp only [mvPolynomialInProof_271, map_sub, map_mul, map_pow, aevalEqB]
  simp only [aevalIdentity_448, hs, hself]
  linear_combination ((x b' * x b' ^ D.N) ^ 2 * secInProof s (some (j, true)) * secInProof s (some (j, false))) * hu +
    (x b' * x b' ^ D.N) ^ 2 * hs1

private theorem aevalEqZero_198 (hT : ∀ j, T.CommGroupTopologicalSpaceOpenData j) (D : E.ModelDerivationCondition) {R : Type} [CommRing R]
    [Algebra k R] {b b' : Fin (r + 1)} {x : Fin (r + 1) → R} (u : Fin t → Rˣ) {v : R} (b'' l : Fin (r + 1))
    (ε : Option (Fin t × Bool)) (hb : x b = 1) (hx : ∀ i, aeval x (ρ i) = 0) (hvImpl : v * x b' = 1) :
    aeval (D.imLmEqReLm b x u) (mvPolynomialInProof_686 D b' b'' l ε) = 0 := by
  obtain ⟨s, hs, hself⟩ := bEqOne_3 hT D hb hx hvImpl
  have hh := aevalEqTotalDegree ((index r t).symm (b', b', none)) (fun l' => (index r t).symm (b', l', none))
    (D.H b' b'' ε) (D.imLmEqReLm b x u) (x b' * x b' ^ D.N) (v • x)
    (fun l' => by
      rw [indexEqAeval, D.hMvPolynomialIdentity, map_pow, aeval_X, secEqOne, mul_one, Pi.smul_apply, smul_eq_mul]
      linear_combination (-(x l' * x b' ^ D.N)) * hvImpl)
    (by rw [indexEqAeval, D.hMvPolynomialIdentity, map_pow, aeval_X, secEqOne, mul_one])
  simp only [mvPolynomialInProof_686, map_sub, map_mul, map_pow, aevalEqB, hh]
  simp only [aevalIdentity_448, hs, hself]
  ring

private theorem aevalIdentity_704 (D : E.ModelDerivationCondition) (b : Fin (r + 1)) {R S : Type} [CommRing R] [Algebra k R]
    [CommRing S] [Algebra k S] (f : R →ₐ[k] S) (x : Fin (r + 1) → R) (u : Fin t → Rˣ)
    (p : MvPolynomial (Fin (cardCardCarrier r t + 1)) k) :
    aeval (D.imLmEqReLm b (fun l => f (x l)) fun j => Units.map (f : R →* S) (u j)) p =
      f (aeval (D.imLmEqReLm b x u) p) := by
  have hc : (D.imLmEqReLm b (fun l => f (x l)) fun j => Units.map (f : R →* S) (u j)) =
      fun c => f (D.imLmEqReLm b x u c) := by
    funext c
    have hH : ∀ q : MvPolynomial (Fin (r + 1)) k, aeval (fun l => f (x l)) q = f (aeval x q) := fun q =>
      (AlgHom.congr_fun (comp_aeval x f) q).symm
    have hU : ∀ ε, secInProof (fun j => Units.map (f : R →* S) (u j)) ε = f (secInProof u ε) := by
      rintro (_ | ⟨j, _ | _⟩) <;> simp [secInProof]
    simp only [ModelDerivationCondition.imLmEqReLm, hH, hU, map_mul]
  rw [hc]
  exact (AlgHom.congr_fun (comp_aeval (D.imLmEqReLm b x u) f) p).symm

private theorem aevalEqZero_133 (D : E.ModelDerivationCondition) (b b' : Fin (r + 1))
    (p : MvPolynomial (Fin (cardCardCarrier r t + 1)) k)
    (hp : ∀ (R : Type) [CommRing R] [Algebra k R] (x : Fin (r + 1) → R) (u : Fin t → Rˣ) (v : R), x b = 1 →
      (∀ i, aeval x (ρ i) = 0) → v * x b' = 1 → aeval (D.imLmEqReLm b x u) p = 0) :
    ∃ M : ℕ, ∀ (R : Type) [CommRing R] [Algebra k R] (x : Fin (r + 1) → R) (u : Fin t → Rˣ), x b = 1 →
      (∀ i, aeval x (ρ i) = 0) → x b' ^ M * aeval (D.imLmEqReLm b x u) p = 0 := by
  classical
  let G : Set (MvPolynomial (Fin (r + 1) ⊕ (Fin t × Bool)) k) := Set.range (fun i => rename Sum.inl (ρ i)) ∪
    Set.range (fun j : Fin t => X (Sum.inr (j, true)) * X (Sum.inr (j, false)) - 1)
  let J : Ideal (MvPolynomial (Fin (r + 1) ⊕ (Fin t × Bool)) k) := Ideal.span (insert (X (Sum.inl b) - 1) G)
  let A := MvPolynomial (Fin (r + 1) ⊕ (Fin t × Bool)) k ⧸ J
  have hG : ∀ q ∈ G, Ideal.Quotient.mk J q = 0 := fun q hq =>
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_insert_of_mem _ hq))
  have hmkImpl : ∀ q, aeval (fun s => Ideal.Quotient.mk J (X s)) q = Ideal.Quotient.mk J q := fun q => by
    have h := AlgHom.congr_fun (comp_aeval (R := k) (X : _ → MvPolynomial (Fin (r + 1) ⊕ (Fin t × Bool)) k)
      (Ideal.Quotient.mkₐ k J)) q
    rw [AlgHom.comp_apply, aeval_X_left_apply] at h
    simpa [Ideal.Quotient.mkₐ_eq_mk] using h.symm
  let xA : Fin (r + 1) → A := fun l => Ideal.Quotient.mk J (X (Sum.inl l))
  have hinv : ∀ j : Fin t,
      Ideal.Quotient.mk J (X (Sum.inr (j, true))) * Ideal.Quotient.mk J (X (Sum.inr (j, false))) = 1 := fun j => by
    rw [← map_mul, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk J), ← map_sub]
    exact hG _ (Or.inr ⟨j, rfl⟩)
  let powMemMem : Fin t → Aˣ := fun j => ⟨_, _, hinv j, by rw [mul_comm]; exact hinv j⟩
  have hxb : xA b = 1 := by
    show Ideal.Quotient.mk J (X (Sum.inl b)) = 1
    rw [← map_one (Ideal.Quotient.mk J), Ideal.Quotient.eq]
    exact Ideal.subset_span (Set.mem_insert _ _)
  have aevalInProof_91 : ∀ i, aeval xA (ρ i) = 0 := fun i => by
    have h : aeval xA (ρ i) = Ideal.Quotient.mk J (rename Sum.inl (ρ i)) := by
      rw [← hmkImpl, aeval_rename]; rfl
    rw [h]
    exact hG _ (Or.inl ⟨i, rfl⟩)
  let L := Localization.Away (xA b')
  let g : A →ₐ[k] L := IsScalarTower.toAlgHom k A L
  have hgx : ∀ q, aeval (fun l => g (xA l)) q = g (aeval xA q) := fun q =>
    (AlgHom.congr_fun (comp_aeval xA g) q).symm
  have hL := hp L (fun l => g (xA l)) (fun j => Units.map (g : A →* L) (powMemMem j)) (IsLocalization.Away.invSelf (xA b'))
    (by show g (xA b) = 1; rw [hxb, map_one]) (fun i => by rw [hgx, aevalInProof_91, map_zero])
    (by rw [mul_comm]; exact IsLocalization.Away.mul_invSelf (S := L) (xA b'))
  rw [aevalIdentity_704] at hL
  have hL' : algebraMap A L (aeval (D.imLmEqReLm b xA powMemMem) p) = 0 := hL
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (xA b')) L _).1 hL'
  have hn' : xA b' ^ n * aeval (D.imLmEqReLm b xA powMemMem) p = 0 := hn
  refine ⟨n, fun R _ _ x u hb hx => ?_⟩
  let e : Fin (r + 1) ⊕ (Fin t × Bool) → R :=
    Sum.elim x fun finValuation => if finValuation.2 then (u finValuation.1 : R) else ((u finValuation.1)⁻¹ : Rˣ)
  have hkerImpl : J ≤ RingHom.ker (aeval e : MvPolynomial (Fin (r + 1) ⊕ (Fin t × Bool)) k →ₐ[k] R) := by
    rw [Ideal.span_le]
    rintro q (rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩)
    · simp [e, hb]
    · simp [e, aeval_rename, hx]
    · simp [e]
  let φ : A →ₐ[k] R := Ideal.Quotient.liftₐ J (aeval e) fun q hq => hkerImpl hq
  have hφ : ∀ q, φ (Ideal.Quotient.mk J q) = aeval e q := fun q => rfl
  have sumSubtypeAddSumSubtype_2 : ∀ l, φ (xA l) = x l := fun l => by
    show φ (Ideal.Quotient.mk J (X (Sum.inl l))) = x l
    rw [hφ, aeval_X]
    rfl
  have hx' : (fun l => φ (xA l)) = x := funext sumSubtypeAddSumSubtype_2
  have hu' : (fun j => Units.map (φ : A →* R) (powMemMem j)) = u := funext fun j => Units.ext (by
    show φ (Ideal.Quotient.mk J (X (Sum.inr (j, true)))) = u j
    rw [hφ, aeval_X]
    rfl)
  have h := congrArg φ hn'
  rw [map_mul, map_pow, map_zero, ← aevalIdentity_704 D b φ xA powMemMem p, sumSubtypeAddSumSubtype_2 b', hx', hu'] at h
  exact h

private theorem aevalEqZero_128 (D : E.ModelDerivationCondition) (b' : Fin (r + 1))
    (G : MvPolynomial (Fin (cardCardCarrier r t + 1)) k)
    (hG : ∀ (b : Fin (r + 1)) (R : Type) [CommRing R] [Algebra k R] (x : Fin (r + 1) → R) (u : Fin t → Rˣ)
      (v : R), x b = 1 → (∀ i, aeval x (ρ i) = 0) → v * x b' = 1 → aeval (D.imLmEqReLm b x u) G = 0) :
    ∃ m : ℕ, ∀ (b : Fin (r + 1)) (R : Type) [CommRing R] [Algebra k R] (x : Fin (r + 1) → R) (u : Fin t → Rˣ),
      x b = 1 → (∀ i, aeval x (ρ i) = 0) → aeval (D.imLmEqReLm b x u) (mvPolynomialInProof_1010 k (b', b', none) ^ m * G) = 0 := by
  choose M hM using fun b => aevalEqZero_133 D b b' G (hG b)
  refine ⟨∑ b, M b, fun b R _ _ x u hb hx => ?_⟩
  have hle : M b ≤ (D.N + 1) * ∑ b, M b :=
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  rw [map_mul, map_pow, aevalEqB, ← pow_succ', ← pow_mul, hd, pow_add, mul_comm (x b' ^ M b),
    mul_assoc, hM b R x u hb hx, mul_zero]

def ModelDerivationCondition.CardFilterCardCondition (D : E.ModelDerivationCondition) {n : ℕ} (ρ' : Fin n → MvPolynomial (Fin (cardCardCarrier r t + 1)) k) : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra k R] (b : Fin (r + 1)) (x : Fin (r + 1) → R) (u : Fin t → Rˣ), x b = 1 →
    (∀ i, aeval x (ρ i) = 0) → ∀ i, aeval (D.imLmEqReLm b x u) (ρ' i) = 0

def ModelDerivationCondition.CutOutInWeightImpl (D : E.ModelDerivationCondition) {n : ℕ} (ρ' : Fin n → MvPolynomial (Fin (cardCardCarrier r t + 1)) k) : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra k R] (b : Fin (r + 1)) (y : Fin (cardCardCarrier r t + 1) → R),
    y ((index r t).symm (b, b, none)) = 1 → (∀ i, aeval y (ρ' i) = 0) →
    ∃ (x : Fin (r + 1) → R) (u : Fin t → Rˣ), x b = 1 ∧ (∀ i, aeval x (ρ i) = 0) ∧ y = D.imLmEqReLm b x u

theorem ModelDerivationCondition.specIffMvPolynomial (hρ : Homogeneous ρ) (hT : ∀ j, T.CommGroupTopologicalSpaceOpenData j) (D : E.ModelDerivationCondition) :
    ∃ (n : ℕ) (ρ' : Fin n → MvPolynomial (Fin (cardCardCarrier r t + 1)) k), Homogeneous ρ' ∧ D.CardFilterCardCondition ρ' ∧ D.CutOutInWeightImpl ρ' := by
  classical
  obtain ⟨S, hCircleMap_5, hS⟩ := aevalEqZero_205 ρ
  choose mU hMeasurableSetIdentity using fun (b' : Fin (r + 1)) (j : Fin t) => aevalEqZero_128 D b' (mvPolynomialInProof_271 k b' j)
    fun b R _ _ x u v hb hx hvImpl => aevalEqZero_181 hT D u j hb hx hvImpl
  choose addMembership hMulLeT using fun (b' : Fin (r + 1)) (c : CardCarrier r t) =>
    aevalEqZero_128 D b' (mvPolynomialInProof_686 D b' c.1 c.2.1 c.2.2)
      fun b R _ _ x u v hb hx hvImpl => aevalEqZero_198 hT D u c.1 c.2.1 c.2.2 hb hx hvImpl
  let φ : (Fin (r + 1) × S) ⊕ (Fin (r + 1) × Fin t) ⊕ (Fin (r + 1) × CardCarrier r t) →
      MvPolynomial (Fin (cardCardCarrier r t + 1)) k := fun f => match f with
    | .inl (b, q) => mvPolynomialInProof_1008 k b q.1
    | .inr (.inl (b', j)) => mvPolynomialInProof_1010 k (b', b', none) ^ mU b' j * mvPolynomialInProof_271 k b' j
    | .inr (.inr (b', c)) => mvPolynomialInProof_1010 k (b', b', none) ^ addMembership b' c * mvPolynomialInProof_686 D b' c.1 c.2.1 c.2.2
  have hX : ∀ c : CardCarrier r t, (mvPolynomialInProof_1010 k c).IsHomogeneous 1 := fun c => isHomogeneous_X k _
  have hhom : ∀ f, ∃ e, (φ f).IsHomogeneous e := by
    rintro (⟨b, q, hq⟩ | ⟨b', j⟩ | ⟨b', c⟩)
    · obtain ⟨i, rfl⟩ := hCircleMap_5 hq
      obtain ⟨e, he⟩ := hρ i
      exact ⟨e, he.rename_isHomogeneous⟩
    · have h2 : (mvPolynomialInProof_1010 k (b', b', none) ^ 2).IsHomogeneous (1 + 1) := (hX _).pow 2
      exact ⟨_, ((hX _).pow _).mul (((hX _).mul (hX _)).sub h2)⟩
    · have h1 := (hX (c.1, c.2.1, c.2.2)).mul ((hX (b', b', none)).pow ((D.H b' c.1 c.2.2).totalDegree + 1))
      have h2 := ((hX (b', c.2.1, none)).mul (mvPolynomialTotalDegree_2 ((index r t).symm (b', b', none))
        (fun l' => (index r t).symm (b', l', none)) (D.H b' c.1 c.2.2))).mul (hX (b', b', c.2.2))
      rw [show 1 + 1 * ((D.H b' c.1 c.2.2).totalDegree + 1) = 1 + (D.H b' c.1 c.2.2).totalDegree + 1 by ring] at h1
      exact ⟨_, ((hX _).pow _).mul (h1.sub h2)⟩
  have hvan : ∀ (R : Type) [CommRing R] [Algebra k R] (b : Fin (r + 1)) (x : Fin (r + 1) → R) (u : Fin t → Rˣ),
      x b = 1 → (∀ i, aeval x (ρ i) = 0) → ∀ f, aeval (D.imLmEqReLm b x u) (φ f) = 0 := by
    intro R _ _ b x u hb hx f
    rcases f with ⟨b', q, hq⟩ | ⟨b', j⟩ | ⟨b', c⟩
    · obtain ⟨i, rfl⟩ := hCircleMap_5 hq
      obtain ⟨e, he⟩ := hρ i
      have h : (D.imLmEqReLm b x u ∘ fun l => (index r t).symm (b', l, none)) = fun l => x b' ^ D.N * x l :=
        funext fun l => by
          rw [Function.comp_apply, indexEqAeval, D.hMvPolynomialIdentity, map_pow, aeval_X, secEqOne, mul_one, mul_comm]
      show aeval (D.imLmEqReLm b x u) (mvPolynomialInProof_1008 k b' (ρ i)) = 0
      rw [mvPolynomialInProof_1008, aeval_rename, h, aevalEqAlgebraMap_2 he, hx i, mul_zero]
    · exact hMeasurableSetIdentity b' j b R x u hb hx
    · exact hMulLeT b' c b R x u hb hx
  have hCutEqMin : ∀ (R : Type) [CommRing R] [Algebra k R] (b : Fin (r + 1)) (y : Fin (cardCardCarrier r t + 1) → R),
      y ((index r t).symm (b, b, none)) = 1 → (∀ f, aeval y (φ f) = 0) →
      ∃ (x : Fin (r + 1) → R) (u : Fin t → Rˣ), x b = 1 ∧ (∀ i, aeval x (ρ i) = 0) ∧ y = D.imLmEqReLm b x u := by
    intro R _ _ b y hy h
    have hY : ∀ c, aeval y (mvPolynomialInProof_1010 k c) = y ((index r t).symm c) := fun c => aeval_X _ _
    let x : Fin (r + 1) → R := fun l => y ((index r t).symm (b, l, none))
    have hU : ∀ j, y ((index r t).symm (b, b, some (j, true))) * y ((index r t).symm (b, b, some (j, false))) = 1 :=
      fun j => by
        have h' := h (.inr (.inl (b, j)))
        simp only [φ, mvPolynomialInProof_271, map_mul, map_sub, map_pow, hY, hy, one_pow, one_mul] at h'
        exact sub_eq_zero.1 h'
    let u : Fin t → Rˣ := fun j => ⟨_, _, hU j, by rw [mul_comm]; exact hU j⟩
    have hx : ∀ i, aeval x (ρ i) = 0 := hS R x fun q hq => by
      have h' := h (.inl (b, ⟨q, hq⟩))
      simp only [φ, mvPolynomialInProof_1008, aeval_rename] at h'
      exact h'
    have hu : ∀ ε, y ((index r t).symm (b, b, ε)) = secInProof u ε := by
      rintro (_ | ⟨j, _ | _⟩)
      · rw [secEqOne]; exact hy
      · rfl
      · rfl
    have key : ∀ b'' l ε, y ((index r t).symm (b'', l, ε)) =
        y ((index r t).symm (b, l, none)) * aeval x (D.H b b'' ε) * secInProof u ε := by
      intro b'' l ε
      have h' := h (.inr (.inr (b, (b'', l, ε))))
      have hh := aevalEqTotalDegree ((index r t).symm (b, b, none)) (fun l' => (index r t).symm (b, l', none))
        (D.H b b'' ε) y 1 x (fun l' => (one_mul _).symm) hy
      simp only [φ, mvPolynomialInProof_686, map_mul, map_sub, map_pow, hY, hh, hu, secEqOne, one_pow, one_mul,
        mul_one] at h'
      linear_combination h'
    refine ⟨x, u, hy, hx, funext fun c => ?_⟩
    have hc := key (index r t c).1 (index r t c).2.1 (index r t c).2.2
    simp only [Prod.mk.eta, Equiv.symm_apply_apply] at hc
    rw [hc]
    rfl
  let e := Fintype.equivFin ((Fin (r + 1) × S) ⊕ (Fin (r + 1) × Fin t) ⊕ (Fin (r + 1) × CardCarrier r t))
  refine ⟨_, fun i => φ (e.symm i), fun i => hhom _, fun R _ _ b x u hb hx i => hvan R b x u hb hx _,
    fun R _ _ b y hy h => hCutEqMin R b y hy fun f => ?_⟩
  simpa only [Equiv.symm_apply_apply] using h (e f)

end GroupMapIdProjData
end Corollaries.LogCotangent
