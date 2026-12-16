module
public import P.EffectiveFunctionFields.DivisorialForms.MvPolynomialNeBoundedDegree
public import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.SizedThetaPresentations
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.EffectiveAlgebra Fintype
open scoped Nat

namespace IdxSumTsubDistribTheory

variable {σ τ : Type} {G : ℕ → ℕ}



private theorem oneLeIdeal [Finite σ] {κ : Type} (I : Ideal (MvPolynomial σ ℤ)) (f : κ → MvPolynomial σ ℤ) (N : ℕ)
    (hsatImpl : ∀ F ∈ I, ∃ a : ℕ, N ^ a • F ∈ Ideal.span (Set.range f)) :
    ∃ a₀ : ℕ, 1 ≤ a₀ ∧ ∀ F ∈ I, N ^ a₀ • F ∈ Ideal.span (Set.range f) := by
  classical
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian I : I.FG)
  choose! a ha using hsatImpl
  refine ⟨1 + ∑ x ∈ s, a x, le_add_right le_rfl, ?_⟩
  have hle : I ≤ Submodule.comap (LinearMap.mulLeft (MvPolynomial σ ℤ) ((N : MvPolynomial σ ℤ) ^ (1 + ∑ x ∈ s, a x)))
      (Ideal.span (Set.range f)) := by
    rw [← hs, Ideal.span_le]
    intro x hx
    have hxI : x ∈ I := hs ▸ Ideal.subset_span hx
    have hax : a x ≤ 1 + ∑ y ∈ s, a y :=
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hx).trans (Nat.le_add_left _ _)
    have h1 := ha x hxI
    rw [nsmul_eq_mul, Nat.cast_pow] at h1
    show (N : MvPolynomial σ ℤ) ^ (1 + ∑ y ∈ s, a y) * x ∈ Ideal.span (Set.range f)
    rw [← Nat.sub_add_cancel hax, pow_add, mul_assoc]
    exact Ideal.mul_mem_left _ _ h1
  intro F hF
  have := hle hF
  simpa [nsmul_eq_mul, Nat.cast_pow] using this

private theorem mulMemRadical {R : Type} [CommRing R] {J K : Ideal R} {c z : R} (hJK : ∀ y ∈ J, c * y ∈ K)
    (hz : z ∈ J.radical) : c * z ∈ K.radical := by
  obtain ⟨k, hk⟩ := hz
  refine ⟨k + 1, ?_⟩
  have : (c * z) ^ (k + 1) = (c ^ k * z) * (c * z ^ k) := by ring
  rw [this]
  exact Ideal.mul_mem_left _ _ (hJK _ hk)

private theorem mulMemIdeal_9 {κ : Type} (q : κ → MvPolynomial σ ℤ) (u : MvPolynomial σ ℤ) (N : ℕ)
    (hN : (N : MvPolynomial (Option σ) ℤ) ∈ Ideal.span (Set.range fun o : Option κ =>
      o.elim (1 - X none * rename some u) fun j => rename some (q j))) :
    C (N : ℤ) * u ∈ (Ideal.span (Set.range q)).radical := by
  classical
  set J := Ideal.span (Set.range q)
  let L := Localization.Away u
  let θ : MvPolynomial (Option σ) ℤ →+* L :=
    eval₂Hom (Int.castRingHom L) fun o : Option σ => o.elim (IsLocalization.Away.invSelf u) fun i =>
      algebraMap (MvPolynomial σ ℤ) L (X i)
  have hθ : ∀ p, θ (rename some p) = algebraMap _ L p := by
    intro p
    have fIdentity : (eval₂Hom (Int.castRingHom L) fun i => algebraMap (MvPolynomial σ ℤ) L (X i)) =
        algebraMap (MvPolynomial σ ℤ) L := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp
      · intro i; simp
    show eval₂ _ _ (rename some p) = _
    rw [eval₂_rename]
    exact congrArg (fun ψ : MvPolynomial σ ℤ →+* L => ψ p) fIdentity
  have hmem : θ (N : MvPolynomial (Option σ) ℤ) ∈ J.map (algebraMap _ L) := by
    have h1 := Ideal.mem_map_of_mem θ hN
    rw [Ideal.map_span] at h1
    refine (Ideal.span_le.mpr ?_) h1
    rintro _ ⟨_, ⟨o, rfl⟩, rfl⟩
    cases o with
    | none =>
      simp only [Option.elim, map_sub, map_one, map_mul, hθ]
      have : θ (X none) = IsLocalization.Away.invSelf u := by simp [θ]
      rw [this, mul_comm, IsLocalization.Away.mul_invSelf, sub_self]
      exact Ideal.zero_mem _
    | some j =>
      simp only [Option.elim, hθ]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨j, rfl⟩)
  rw [map_natCast, ← map_natCast (algebraMap (MvPolynomial σ ℤ) L)] at hmem
  obtain ⟨⟨⟨a, ha⟩, ⟨s, hs⟩⟩, hx⟩ := (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers u) L).mp hmem
  rw [← map_mul, IsLocalization.eq_iff_exists (Submonoid.powers u) L] at hx
  obtain ⟨⟨c, hc⟩, hcx⟩ := hx
  obtain ⟨i, rfl⟩ := hs
  obtain ⟨j, rfl⟩ := hc
  simp only at hcx
  have hJImpl : (N : MvPolynomial σ ℤ) * u ^ (j + i) ∈ J := by
    have : (N : MvPolynomial σ ℤ) * u ^ (j + i) = u ^ j * ((N : MvPolynomial σ ℤ) * u ^ i) := by ring
    rw [this, hcx]
    exact Ideal.mul_mem_left _ _ ha
  refine ⟨j + i + 1, ?_⟩
  have : (C (N : ℤ) * u) ^ (j + i + 1) = ((N : MvPolynomial σ ℤ) ^ (j + i) * u) * ((N : MvPolynomial σ ℤ) * u ^ (j + i)) := by
    rw [map_natCast]; ring
  rw [this]
  exact Ideal.mul_mem_left _ _ hJImpl

private theorem pderivGtSingle {w : σ → ℕ} {p : MvPolynomial σ ℤ} {e : ℕ} (hp : p.IsWeightedHomogeneous w e)
    (j : σ) : (pderiv j p).IsWeightedHomogeneous w (e - w j) ∧ (pderiv j p ≠ 0 → w j ≤ e) := by
  classical
  have key : ∀ m, (pderiv j p).coeff m ≠ 0 → Finsupp.weight w m + w j = e := by
    intro m hm
    rw [coeff_pderiv] at hm
    have h1 := hp (left_ne_zero_of_mul hm)
    rw [map_add] at h1
    simpa [Finsupp.weight_apply, Finsupp.sum_single_index] using h1
  refine ⟨fun m hm => ?_, fun h => ?_⟩
  · have := key m hm; omega
  · obtain ⟨m, hm⟩ := ne_zero_iff.mp h
    have := key m hm; omega




private theorem matrixGtPderiv_4 {ι : Type} [Fintype ι] [DecidableEq ι] {w : σ → ℕ} (v : ι → σ)
    (q : ι → MvPolynomial σ ℤ) (e : ι → ℕ) (hq : ∀ i, (q i).IsWeightedHomogeneous w (e i)) :
    ∃ d, (Matrix.of fun i j : ι => pderiv (v j) (q i)).det.IsWeightedHomogeneous w d := by
  classical
  refine ⟨∑ i, e i - ∑ i, w (v i), ?_⟩
  rw [← mem_weightedHomogeneousSubmodule, Matrix.det_apply]
  refine Submodule.sum_mem _ fun τ _ => ?_
  rw [Units.smul_def]
  refine Submodule.smul_mem _ _ ?_
  rw [mem_weightedHomogeneousSubmodule]
  by_cases h0 : ∏ i, (Matrix.of fun i j : ι => pderiv (v j) (q i)) (τ i) i = 0
  · rw [h0]; exact isWeightedHomogeneous_zero _ _ _
  have hNeInProof : ∀ i, pderiv (v i) (q (τ i)) ≠ 0 := fun i =>
    (Finset.prod_ne_zero_iff.mp h0) i (Finset.mem_univ _)
  have hle : ∀ i, w (v i) ≤ e (τ i) := fun i => (pderivGtSingle (hq (τ i)) (v i)).2 (hNeInProof i)
  have hsum : ∑ i, (e (τ i) - w (v i)) = ∑ i, e i - ∑ i, w (v i) := by
    rw [Finset.sum_tsub_distrib _ fun i _ => hle i, Equiv.sum_comp τ e]
  rw [← hsum]
  exact IsWeightedHomogeneous.prod _ _ _ fun i _ => (pderivGtSingle (hq (τ i)) (v i)).1

private def minCoeff [Fintype σ] (d : ℕ) (p : MvPolynomial σ ℤ) : (σ → Fin (d + 1)) → Fin (2 ^ (d + 1) + 1) := fun v =>
  ⟨min (p.coeff (Finsupp.equivFunOnFinite.symm fun i => (v i : ℕ)) + 2 ^ d).toNat (2 ^ (d + 1)), by omega⟩

private theorem totalDegreeBound_62 {p : MvPolynomial σ ℤ} {m : σ →₀ ℕ} (hm : m ∈ p.support) (i : σ) :
    m i ≤ p.totalDegree := by
  classical
  refine le_trans ?_ (le_totalDegree hm)
  by_cases hi : i ∈ m.support
  · exact Finset.single_le_sum (f := fun j => m j) (fun _ _ => Nat.zero_le _) hi
  · rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le _

private theorem coeffLeSupport {d : ℕ} {p : MvPolynomial σ ℤ} (hp : Bounded d p) (m : σ →₀ ℕ) :
    (p.coeff m).natAbs ≤ 2 ^ d := by
  classical
  by_cases hm : m ∈ p.support
  · exact le_trans (Finset.single_le_sum (f := fun a => (p.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hm) hp.2
  · rw [notMem_support_iff.mp hm]; simp

private theorem injOnMinCoeff [Fintype σ] (d : ℕ) : Set.InjOn (minCoeff (σ := σ) d) {p | Bounded d p} := by
  classical
  intro p hp q hq hpq
  ext m
  by_cases hmdImpl : ∀ i, m i ≤ d
  · have h := congrFun hpq fun i => ⟨m i, Nat.lt_succ_of_le (hmdImpl i)⟩
    have hm : (Finsupp.equivFunOnFinite.symm fun i => ((⟨m i, Nat.lt_succ_of_le (hmdImpl i)⟩ : Fin (d + 1)) : ℕ)) = m := by
      ext i; simp
    simp only [minCoeff, hm, Fin.mk.injEq] at h
    have h1 := coeffLeSupport hp m
    have h2 := coeffLeSupport hq m
    have h3 : (2 : ℤ) ^ (d + 1) = 2 * 2 ^ d := by ring
    have h4 : ((2 ^ (d + 1) : ℕ) : ℤ) = 2 * 2 ^ d := by push_cast; ring
    omega
  · push Not at hmdImpl
    obtain ⟨i, hi⟩ := hmdImpl
    have hz : ∀ r : MvPolynomial σ ℤ, Bounded d r → r.coeff m = 0 := fun r hr => by
      by_contra h
      have := totalDegreeBound_62 (mem_support_iff.mpr h) i
      have := hr.1
      omega
    rw [hz p hp, hz q hq]


private theorem powBoundInProof_675 (hG : ValuationCondition G) {x y : ℕ} (hxy : x ≤ y) : (x + 2) ^ (x + 2) ≤ G y :=
  ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))).trans (hG.2 y)

private theorem yBound_2 (hG : ValuationCondition G) {x y : ℕ} (h : y ≤ (x + 2) ^ 2) : y ≤ G x :=
  h.trans ((Nat.pow_le_pow_right (by omega) (by omega)).trans (powBoundInProof_675 hG le_rfl))

private theorem xLeK (hG : ValuationCondition G) {x y a b : ℕ} (ha : a ≤ x + 2) (hb : b ≤ x + 2) (h : y ≤ a ^ b) : y ≤ G x :=
  h.trans (((Nat.pow_le_pow_left ha _).trans (Nat.pow_le_pow_right (by omega) hb)).trans (powBoundInProof_675 hG le_rfl))

private theorem powBoundInProof_1616 (hG : ValuationCondition G) {n d : ℕ} (hnd : n ≤ d) : (2 ^ (d + 1) + 1) ^ ((d + 1) ^ n) ≤ G (G d) := by
  have h1 : (2 ^ (d + 1) + 1) ^ ((d + 1) ^ n) ≤ 2 ^ ((d + 2) * (d + 1) ^ n) := by
    rw [pow_mul]
    refine Nat.pow_le_pow_left ?_ _
    rw [pow_succ 2 (d + 1)]
    have := Nat.one_le_two_pow (n := d + 1)
    omega
  have h2 : (d + 2) * (d + 1) ^ n ≤ G d := by
    refine le_trans ?_ (powBoundInProof_675 hG le_rfl)
    calc (d + 2) * (d + 1) ^ n ≤ (d + 2) * (d + 2) ^ n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = (d + 2) ^ (n + 1) := by ring
      _ ≤ (d + 2) ^ (d + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  refine h1.trans ((Nat.pow_le_pow_right (by omega) h2).trans ?_)
  exact xLeK hG (a := 2) (b := G d) (by omega) (by omega) le_rfl

private theorem addLePow_19 (Y : ℕ) : 3 * Y + 2 ≤ (Y + 2) ^ 2 := by nlinarith

private theorem mulBoundInProof_401 (hG : ValuationCondition G) {X a b c d e : ℕ} (hX : 3 ≤ X) (ha : a ≤ X) (hb : b ≤ X) (hc : c ≤ X)
    (hd : d ≤ X) (he : e ≤ X) : a * b * c * d * e ≤ G X := by
  refine xLeK hG (a := X) (b := 5) (by omega) (by omega) ?_
  have : X ^ 5 = X * X * X * X * X := by ring
  rw [this]
  gcongr




private theorem boundedDegree {g g' : ℕ} {p : MvPolynomial σ ℤ} (h : g ≤ g') (hp : Bounded g p) : Bounded g' p := (boundedDegree_2 σ σ g g' p p).1 h hp
private theorem boundedDegree_5 {g : ℕ} {p : MvPolynomial σ ℤ} (hp : Bounded g p) : Bounded g (-p) := (boundedDegree_2 σ σ g g p p).2.2.2.2.1 hp
private theorem boundedDegree_6 {g : ℕ} {p q : MvPolynomial σ ℤ} (hp : Bounded g p) (hq : Bounded g q) : Bounded (g + 1) (p + q) :=
  (boundedDegree_2 σ σ g g p q).2.2.2.2.2.1 hp hq
private theorem boundedDegree_3 {g g' : ℕ} {p q : MvPolynomial σ ℤ} (hp : Bounded g p) (hq : Bounded g' q) : Bounded (g + g') (p * q) :=
  (boundedDegree_2 σ σ g g' p q).2.2.2.2.2.2.1 hp hq
private theorem boundedDegreeMvPolynomial (i : σ) : Bounded 1 (X i : MvPolynomial σ ℤ) := (boundedDegree_2 σ σ 0 0 0 0).2.2.1 i
private theorem boundedDegreeMvPolynomial_4 {g : ℕ} (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) : Bounded g (C m : MvPolynomial σ ℤ) :=
  (boundedDegree_2 σ σ g g 0 0).2.2.2.1 m hm
private theorem boundedDegreeMvPolynomial_5 {g : ℕ} {p : MvPolynomial σ ℤ} (hp : Bounded g p) (i : σ) : Bounded (2 * g) (pderiv i p) :=
  (boundedDegree_2 σ σ g g p p).2.2.2.2.2.2.2.2.1 hp i
private theorem boundedDegreeRename {g : ℕ} {p : MvPolynomial σ ℤ} (f : σ → τ) (hp : Bounded g p) : Bounded g (rename f p) :=
  (boundedDegree_2 σ τ g g p p).2.2.2.2.2.2.2.2.2.1 hp f
private theorem boundedDegreeCard {g : ℕ} [Fintype τ] [DecidableEq τ] (PrimrecConstCondition : Matrix τ τ (MvPolynomial σ ℤ)) (h : ∀ i j, Bounded g (PrimrecConstCondition i j)) :
    Bounded (Fintype.card τ * (g + Fintype.card τ)) PrimrecConstCondition.det :=
  (boundedDegree_2 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 PrimrecConstCondition h


end IdxSumTsubDistribTheory

open IdxSumTsubDistribTheory

variable {g M : ℕ}
theorem mvPolynomialLeEqn {G : ℕ → ℕ} (hG : ValuationCondition G) (hT : ArithmeticAbelianHeightsCondition_8 G) {P : GenRootAlgebraMapWeightedData g M}
    {s B A S : ℕ} (hP : LevelSizedElimConeData P s) (hsB : s ≤ B) (hBA : G^[7] B ≤ A) (hASImpl : G^[3] A ≤ S)
    (hgood : ArithmeticAbelianHeightsCondition_13 g M)
    (f : Fin B → MvPolynomial P.CardCarrier ℤ)
    (hf : ∀ j, f j ∈ P.idealIdentity_3 ∧ Bounded B (f j) ∧ ∃ e, (f j).IsWeightedHomogeneous P.expBound e)
    (hsatImpl : ∀ F ∈ P.idealIdentity_3, ∃ a : ℕ, B ! ^ a • F ∈ Ideal.span (Set.range f))
    {c : ℕ} (hc : 0 < c) (W : Frame g M → MvPolynomial P.CardCarrier ℤ)
    (hW : ∀ f, aeval P.cardCarrier (W f) = c * algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (subalgebraOpens_3 M f))
    (hsizeInProof_2 : ∀ f, Bounded B (W f)) (D : (Fin g → CharZeroDerivationRankGermData g M) → MvPolynomial P.CardCarrier ℤ)
    (hD : ∀ E, aeval P.cardCarrier (D E) = c * algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (subalgebraOpens_4 M E))
    (hDb : ∀ E, Bounded B (D E)) {r : ℕ} (ch : Fin r → MvPolynomial P.CardCarrier ℤ)
    (hch : ∀ k, ∃ n : (CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M) → ℤ, (∀ σ, n σ ≠ 0 → ArithmeticAbelianHeightsCondition_9 σ) ∧
      aeval P.cardCarrier (ch k) = algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (subalgebraOpens_6 M n))
    (boundedDegree_144 : ∀ k, Bounded B (ch k))
    (etaleInProof_14 : ∀ f, (W f).IsWeightedHomogeneous P.expBound (arithmeticAbelianHeights_2 g))
    (isHomogeneousTotalDegree_4 : ∀ E, (D E).IsWeightedHomogeneous P.expBound (g + 2))
    (etaleInProof_15 : ∀ k, (ch k).IsWeightedHomogeneous P.expBound (4 ^ g))
 :
    ∃ (m : ℕ) (chartImpl : Fin m → Fin r × Frame g M × (Fin g → CharZeroDerivationRankGermData g M))
      (eqn : ∀ α, cardCarrier_2 P (chartImpl α).2.1 → MvPolynomial P.CardCarrier ℤ) (Δ : Fin m → MvPolynomial P.CardCarrier ℤ),
      m ≤ S ∧ (∀ α i, eqn α i ∈ P.idealIdentity_3) ∧ (∀ α, ∃ e, (Δ α).IsWeightedHomogeneous P.expBound e) ∧
      (∀ α, (Matrix.of fun i j : cardCarrier_2 P (chartImpl α).2.1 => pderiv (j : P.CardCarrier) (eqn α i)).det ∣ Δ α) ∧
      (∀ α, ∀ F ∈ P.idealIdentity_3, Δ α * F ∈ Ideal.span (Set.range (eqn α))) ∧
      (∀ α, W (chartImpl α).2.1 ∉ P.idealIdentity_3 ∧ D (chartImpl α).2.2 ∉ P.idealIdentity_3 ∧
        C (A ! : ℤ) * (ch (chartImpl α).1 * D (chartImpl α).2.2 * W (chartImpl α).2.1) ∣ Δ α) ∧
      (∀ k f E, C (A ! : ℤ) * (ch k * D E * W f) ∈ (P.idealIdentity_3 ⊔ Ideal.span (Set.range Δ)).radical) ∧
      ∀ α, (∀ i, eqn α i ∈ Set.range f) ∧ ∃ (n : ℕ) (Δ' : MvPolynomial P.CardCarrier ℤ),
        (∃ a, n ∣ S ! ^ a) ∧ Δ α = n • Δ' ∧ Bounded S Δ' ∧
        (Matrix.of fun i j : cardCarrier_2 P (chartImpl α).2.1 => pderiv (j : P.CardCarrier) (eqn α i)).det ∣ Δ' ∧
        ∀ j, Δ' * f j ∈ Ideal.span (Set.range (eqn α)) := by
  classical
  have hgs : g ≤ s := by have := hP.level; omega
  have hLevelIdentity_4 : 3 ≤ B := by have := hP.level; have := hgood.1; have := hgood.2.1; omega
  have hIs : Fintype.card P.CardCarrier ≤ s := by
    obtain ⟨τ, _, y, hy, -, hι, -⟩ := hP.sized
    rw [Fintype.card_sum] at hι
    omega
  have hIB : Fintype.card P.CardCarrier ≤ B := hIs.trans hsB
  have hCBound_2 : Fintype.card (CharZeroDerivationRankGermData g M) ≤ B :=
    (Fintype.card_le_of_injective _ Sum.inl_injective).trans hIB
  have hitImpl : ∀ {i j : ℕ}, i ≤ j → G^[i] B ≤ G^[j] B := fun h => hG.powLeSize h le_rfl
  have hMatrixBound_13 : B ≤ A := (hitImpl (Nat.zero_le 7)).trans hBA
  have hPowEqHcast : A ≤ S := (hG.bLePow 3 A).trans hASImpl
  have hPowIdentity_567 : G^[7] B ≤ S := hBA.trans hPowEqHcast
  obtain ⟨a₀, ha₀, hn⟩ : ∃ a₀ : ℕ, 1 ≤ a₀ ∧ ∀ F ∈ P.idealIdentity_3, (A ! ^ a₀) • F ∈ Ideal.span (Set.range f) := by
    obtain ⟨a₀, ha₀, h⟩ := oneLeIdeal P.idealIdentity_3 f (B !) hsatImpl
    obtain ⟨c', hc'⟩ := Nat.factorial_dvd_factorial hMatrixBound_13
    refine ⟨a₀, ha₀, fun F hF => ?_⟩
    rw [hc', mul_pow, mul_comm, mul_smul]
    exact Submodule.smul_of_tower_mem _ _ (h F hF)
  let rep : Fin r → Fin r := fun k => (Finset.univ.filter fun j => ch j = ch k).min' ⟨k, by simp⟩
  have hRepIdentity_8 : ∀ k, ch (rep k) = ch k := fun k =>
    (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter fun j => ch j = ch k) ⟨k, by simp⟩)).2
  have hRepIdentity_6 : ∀ k k', ch k = ch k' → rep k = rep k' := by
    intro k k' h
    simp only [rep]
    congr 1
    simp [h]
  have hRepIdentity_5 : ∀ k, rep (rep k) = rep k := fun k => hRepIdentity_6 _ _ (hRepIdentity_8 k)
  let minor : ∀ fr : Frame g M, (cardCarrier_2 P fr → Fin B) → MvPolynomial P.CardCarrier ℤ := fun fr selImpl =>
    (Matrix.of fun i j : cardCarrier_2 P fr => pderiv (j : P.CardCarrier) (f (selImpl i))).det
  let good : (Σ t : Fin r × Frame g M × (Fin g → CharZeroDerivationRankGermData g M),
      (cardCarrier_2 P t.2.1 → Fin B) × MvPolynomial P.CardCarrier ℤ) → Prop := fun x =>
    rep x.1.1 = x.1.1 ∧ W x.1.2.1 ∉ P.idealIdentity_3 ∧ D x.1.2.2 ∉ P.idealIdentity_3 ∧ Bounded (G^[2] B) x.2.2 ∧
      (∃ e, x.2.2.IsWeightedHomogeneous P.expBound e) ∧
      ∀ F ∈ Ideal.span (Set.range f), x.2.2 * F ∈ Ideal.span (Set.range (f ∘ x.2.1))
  let Idx := {x // good x}
  let T := ((P.CardCarrier → Fin (B + 1)) → Fin (2 ^ (B + 1) + 1)) × Frame g M × (Fin g → CharZeroDerivationRankGermData g M) ×
    (P.CardCarrier → Option (Fin B)) × ((P.CardCarrier → Fin (G^[2] B + 1)) → Fin (2 ^ (G^[2] B + 1) + 1))
  let enc : Idx → T := fun x => (minCoeff B (ch x.1.1.1), x.1.1.2.1, x.1.1.2.2,
    fun i => if hi : i ∈ cardCarrier_2 P x.1.1.2.1 then some (x.1.2.1 ⟨i, hi⟩) else none, minCoeff (G^[2] B) x.1.2.2)
  have xEmb : Function.Injective enc := by
    rintro ⟨⟨⟨k, fr, E⟩, selImpl, h⟩, hx⟩ ⟨⟨⟨k', fr', E'⟩, hSubmoduleIdentityCard, h'⟩, hx'⟩ he
    have heImpl : (minCoeff B (ch k), fr, E, _, minCoeff (G^[2] B) h) = (minCoeff B (ch k'), fr', E', _, minCoeff (G^[2] B) h') := he
    simp only [Prod.mk.injEq] at heImpl
    obtain ⟨h1, h2, h3, h4, h5⟩ := heImpl
    subst h2 h3
    have hk : ch k = ch k' := injOnMinCoeff B (boundedDegree_144 k) (boundedDegree_144 k') h1
    have hkkImpl : k = k' := calc k = rep k := hx.1.symm
      _ = rep k' := hRepIdentity_6 _ _    hk
      _ = k' := hx'.1
    subst hkkImpl
    have hh : h = h' := injOnMinCoeff _ hx.2.2.2.1 hx'.2.2.2.1 h5
    subst hh
    have hs : selImpl = hSubmoduleIdentityCard := by
      funext i
      have := congrFun h4 i.1
      simpa [i.2] using this
    subst hs
    rfl
  let i1Impl : Fintype ((P.CardCarrier → Fin (B + 1)) → Fin (2 ^ (B + 1) + 1)) := inferInstance
  let i2Impl : Fintype (Frame g M) := inferInstance
  let i3Impl : Fintype (Fin g → CharZeroDerivationRankGermData g M) := inferInstance
  let i4Impl : Fintype (P.CardCarrier → Option (Fin B)) := inferInstance
  let powBoundInProof_12 : Fintype ((P.CardCarrier → Fin (G^[2] B + 1)) → Fin (2 ^ (G^[2] B + 1) + 1)) := inferInstance
  have : Finite T := by dsimp only [T]; infer_instance
  have : Finite Idx := Finite.of_injective enc xEmb
  let _ : Fintype Idx := Fintype.ofFinite Idx
  have varsX : 3 ≤ G^[4] B := le_trans (by norm_num) ((hG.powBoundInProof_7 B).trans (hitImpl (by norm_num)))
  have branchInProof_26 : ∀ {y}, y ≤ G B → y ≤ G^[4] B := fun h => h.trans (hitImpl (i := 1) (by norm_num))
  have hPowIdentity_559 : ∀ {y}, y ≤ G (G B) → y ≤ G^[4] B := fun h => h.trans (hitImpl (i := 2) (by norm_num))
  have hIdealEqPosOfNeZero_2 : Nat.card P.CardCarrier = Fintype.card P.CardCarrier := Nat.card_eq_fintype_card
  have hc1 : Nat.card ((P.CardCarrier → Fin (B + 1)) → Fin (2 ^ (B + 1) + 1)) ≤ G^[4] B := by
    rw [Nat.card_fun, Nat.card_fun, hIdealEqPosOfNeZero_2]
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
    exact hPowIdentity_559 (powBoundInProof_1616 hG hIB)
  have hc2Impl : Nat.card (Frame g M) ≤ G^[4] B := by
    have hsi : Fintype.card (arithmeticAbelianHeights g) ≤ g * g :=
      (Fintype.card_subtype_le _).trans (by simp)
    rw [Nat.card_fun, Finite.card_option, Nat.card_eq_fintype_card (α := CharZeroDerivationRankGermData g M),
      Nat.card_eq_fintype_card (α := arithmeticAbelianHeights g)]
    have hgB : g * g ≤ B * B := Nat.mul_le_mul (hgs.trans hsB) (hgs.trans hsB)
    have hsq : B * B + 1 ≤ G B := yBound_2 hG (by nlinarith)
    refine hPowIdentity_559 ((xLeK hG (x := B * B + 1) (by nlinarith) (by omega) le_rfl).trans (hG.1 hsq))
  have hc3 : Nat.card (Fin g → CharZeroDerivationRankGermData g M) ≤ G^[4] B := by
    rw [Nat.card_fun, Nat.card_eq_fintype_card (α := CharZeroDerivationRankGermData g M), Nat.card_eq_fintype_card (α := Fin g),
      Fintype.card_fin]
    exact branchInProof_26 (xLeK hG (by omega) (by omega) le_rfl)
  have hc4Impl : Nat.card (P.CardCarrier → Option (Fin B)) ≤ G^[4] B := by
    rw [Nat.card_fun, Finite.card_option, hIdealEqPosOfNeZero_2, Nat.card_eq_fintype_card (α := Fin B), Fintype.card_fin]
    exact branchInProof_26 (xLeK hG (by omega) (by omega) le_rfl)
  have complexInProof_9 : Nat.card ((P.CardCarrier → Fin (G^[2] B + 1)) → Fin (2 ^ (G^[2] B + 1) + 1)) ≤ G^[4] B := by
    rw [Nat.card_fun, Nat.card_fun, hIdealEqPosOfNeZero_2]
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
    exact powBoundInProof_1616 hG (hIB.trans (hitImpl (Nat.zero_le 2)))
  have hDvdIdentity : Fintype.card Idx ≤ G^[5] B := by
    rw [← Nat.card_eq_fintype_card]
    refine (Nat.card_le_card_of_injective enc xEmb).trans ?_
    dsimp only [T]
    rw [Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_prod, ← mul_assoc, ← mul_assoc, ← mul_assoc]
    exact mulBoundInProof_401 hG varsX hc1 hc2Impl hc3 hc4Impl complexInProof_9
  let m := Fintype.card Idx
  let eq : Idx ≃ Fin m := Fintype.equivFin Idx
  let chartImpl : Fin m → Fin r × Frame g M × (Fin g → CharZeroDerivationRankGermData g M) := fun α => (eq.symm α).1.1
  let eqn : ∀ α, cardCarrier_2 P (chartImpl α).2.1 → MvPolynomial P.CardCarrier ℤ := fun α i => f ((eq.symm α).1.2.1 i)
  let Δ' : Fin m → MvPolynomial P.CardCarrier ℤ := fun α => ch (chartImpl α).1 * D (chartImpl α).2.2 * W (chartImpl α).2.1 *
    minor (chartImpl α).2.1 (eq.symm α).1.2.1 * (eq.symm α).1.2.2
  let n := A ! ^ a₀
  let Δ : Fin m → MvPolynomial P.CardCarrier ℤ := fun α => n • Δ' α
  have hcast : ∀ k : ℕ, (k : MvPolynomial P.CardCarrier ℤ) = C (k : ℤ) := fun k => (map_natCast C k).symm
  have hΔ : ∀ α, Δ α = C (n : ℤ) * Δ' α := fun α => by simp only [Δ, nsmul_eq_mul, hcast]
  have hBoundedDegreeEqBy_12 : ∀ α, Bounded (G^[4] B) (Δ' α) := by
    intro α
    have ht : Fintype.card (cardCarrier_2 P (chartImpl α).2.1) ≤ B :=
      (Fintype.card_le_of_injective _ Subtype.val_injective).trans hIB
    have hminImpl := boundedDegreeCard (Matrix.of fun i j : cardCarrier_2 P (chartImpl α).2.1 =>
      pderiv (j : P.CardCarrier) (f ((eq.symm α).1.2.1 i))) fun i j => boundedDegreeMvPolynomial_5 (hf _).2.1 _
    have h1 := boundedDegree_3 (boundedDegree_3 (boundedDegree_3 (boundedDegree_3 (boundedDegree_144 (chartImpl α).1) (hDb (chartImpl α).2.2))
      (hsizeInProof_2 (chartImpl α).2.1)) hminImpl) (eq.symm α).2.2.2.2.1
    refine boundedDegree ?_ h1
    have finsuppSingle_53 : B + B + B + Fintype.card (cardCarrier_2 P (chartImpl α).2.1) *
        (2 * B + Fintype.card (cardCarrier_2 P (chartImpl α).2.1)) ≤ G (G B) := by
      refine le_trans ?_ (hG.1 (hG.valuationStrictBound_2 B).le)
      refine xLeK hG (x := B) (a := B + 2) (b := 3) (by omega) (by omega) ?_
      have h4 := Nat.mul_le_mul ht (Nat.add_le_add_left ht (2 * B))
      have h3 : B * (2 * B + B) + (B + B + B) ≤ (B + 2) ^ 3 := by nlinarith [Nat.zero_le (B ^ 3)]
      linarith
    have h2 : G (G B) + G^[2] B ≤ G^[3] B := yBound_2 hG (by
      show G (G B) + G (G B) ≤ (G (G B) + 2) ^ 2
      nlinarith)
    calc _ ≤ G (G B) + G^[2] B := Nat.add_le_add_right finsuppSingle_53 _
      _ ≤ G^[3] B := h2
      _ ≤ G^[4] B := hitImpl (by norm_num)
  refine ⟨m, chartImpl, eqn, Δ, hDvdIdentity.trans ((hitImpl (by norm_num)).trans hPowIdentity_567), fun α i => (hf _).1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro α
    obtain ⟨submoduleGt_4, formHeightInProof_11⟩ := (eq.symm α).2.2.2.2.2.1
    choose efImpl hef using fun j => (hf j).2.2
    obtain ⟨zilberPinkConjectureEqToL, hdm⟩ := matrixGtPderiv_4 (w := P.expBound)
      (fun j : cardCarrier_2 P (chartImpl α).2.1 => (j : P.CardCarrier)) (fun i => f ((eq.symm α).1.2.1 i))
      (fun i => efImpl ((eq.symm α).1.2.1 i)) fun i => hef _
    refine ⟨0 + (4 ^ g + (g + 2) + arithmeticAbelianHeights_2 g + zilberPinkConjectureEqToL + submoduleGt_4), ?_⟩
    rw [hΔ]
    exact (isWeightedHomogeneous_C _ _).mul ((((etaleInProof_15 _).mul (isHomogeneousTotalDegree_4 _)).mul (etaleInProof_14 _)).mul hdm |>.mul formHeightInProof_11)
  · intro α
    rw [hΔ]
    exact ((dvd_mul_left _ _).mul_right _).mul_left _
  · intro α F hF
    have hmem := (eq.symm α).2.2.2.2.2.2 _ (hn F hF)
    have e1 : Δ α * F = (ch (chartImpl α).1 * D (chartImpl α).2.2 * W (chartImpl α).2.1 *
        minor (chartImpl α).2.1 (eq.symm α).1.2.1) * ((eq.symm α).1.2.2 * (n • F)) := by
      rw [hΔ, nsmul_eq_mul, hcast]
      simp only [Δ']
      ring
    rw [e1]
    exact Ideal.mul_mem_left _ _ hmem
  · intro α
    refine ⟨(eq.symm α).2.2.1, (eq.symm α).2.2.2.1, ?_⟩
    obtain ⟨a', ha'⟩ : ∃ a', a₀ = a' + 1 := ⟨a₀ - 1, by omega⟩
    refine ⟨C ((A ! : ℤ) ^ a') * minor (chartImpl α).2.1 (eq.symm α).1.2.1 * (eq.symm α).1.2.2, ?_⟩
    have hnc : ((n : ℕ) : ℤ) = (A ! : ℤ) ^ a' * (A ! : ℤ) := by simp [n, ha', pow_succ]
    rw [hΔ, hnc]
    simp only [map_mul, map_pow, Δ']
    ring
  · intro k fr E
    set u := ch k * D E * W fr with hu
    let q : Fin B ⊕ Fin m → MvPolynomial P.CardCarrier ℤ := Sum.elim f Δ'
    let TopIsAlgebraicCondition : Option (Fin B ⊕ Fin m) → MvPolynomial (Option P.CardCarrier) ℤ := fun o =>
      o.elim (1 - X none * rename some u) fun j => rename some (q j)
    have h6Impl : G (G^[5] B) = G^[6] B := (Function.iterate_succ_apply' G 5 B).symm
    have h7 : G (G^[6] B) = G^[7] B := (Function.iterate_succ_apply' G 6 B).symm
    have integerInProof_24 : B ≤ G^[6] B := hitImpl (Nat.zero_le 6)
    have hnz : (((G (G^[6] B))! : ℕ) : MvPolynomial (Option P.CardCarrier) ℤ) ∈ Ideal.span (Set.range TopIsAlgebraicCondition) := by
      refine hT.2.1.2.2.2.1 (G^[6] B) (Option P.CardCarrier) (Option (Fin B ⊕ Fin m)) TopIsAlgebraicCondition ?_ ?_ ?_
      · rw [Fintype.card_option, Fintype.card_option, Fintype.card_sum (α := Fin B), Fintype.card_fin,
          Fintype.card_fin]
        have hMap_12 : B ≤ G^[5] B := hitImpl (Nat.zero_le 5)
        rw [← h6Impl]
        refine yBound_2 hG (le_trans ?_ (addLePow_19 _))
        omega
      · intro o
        cases o with
        | none =>
          have hubImpl : Bounded (B + B + B) u := boundedDegree_3 (boundedDegree_3 (boundedDegree_144 k) (hDb E)) (hsizeInProof_2 fr)
          have h1 := boundedDegree_3 (boundedDegreeMvPolynomial (none : Option P.CardCarrier)) (boundedDegreeRename some hubImpl)
          have h2 : Bounded (1 + (B + B + B)) (1 : MvPolynomial (Option P.CardCarrier) ℤ) := by
            rw [← C_1]; exact boundedDegreeMvPolynomial_4 1 (by simp [Nat.one_le_two_pow])
          have h3 := boundedDegree_6 h2 (boundedDegree_5 h1)
          show Bounded _ (1 - X none * rename some u)
          rw [sub_eq_add_neg]
          have hB1 : 1 + (B + B + B) + 1 ≤ G B := yBound_2 hG (by have := addLePow_19 B; omega)
          exact boundedDegree (hB1.trans (hitImpl (i := 1) (by norm_num))) h3
        | some j =>
          cases j with
          | inl j => exact boundedDegreeRename some (boundedDegree integerInProof_24 (hf j).2.1)
          | inr α => exact boundedDegreeRename some (boundedDegree (hitImpl (by norm_num)) (hBoundedDegreeEqBy_12 α))
      · intro x
        by_contra hcon
        push Not at hcon
        let x' : P.CardCarrier → ℂ := fun i => x (some i)
        have hAevalIdentity_4 : ∀ p : MvPolynomial P.CardCarrier ℤ, aeval x (rename some p) = aeval x' p := fun p => by
          rw [aeval_rename]; rfl
        have hx' : ∀ F ∈ P.idealIdentity_3, aeval x' F = 0 := by
          intro F hF
          obtain ⟨a, ha⟩ := hsatImpl F hF
          have hkerImpl : Ideal.span (Set.range f) ≤ RingHom.ker (aeval x' : MvPolynomial P.CardCarrier ℤ →ₐ[ℤ] ℂ) := by
            rw [Ideal.span_le]
            rintro _ ⟨j, rfl⟩
            have := hcon (some (Sum.inl j))
            simp only [TopIsAlgebraicCondition, Option.elim, q, Sum.elim_inl, hAevalIdentity_4] at this
            exact this
          have h1 := hkerImpl ha
          rw [RingHom.mem_ker, map_nsmul, nsmul_eq_mul] at h1
          refine (mul_eq_zero.mp h1).resolve_left ?_
          exact_mod_cast pow_ne_zero _ (Nat.factorial_ne_zero B)
        have hNeInProof : aeval x' (ch k * D E * W fr) ≠ 0 := by
          have h1 : aeval x (TopIsAlgebraicCondition none) = 1 - x none * aeval x' (ch k * D E * W fr) := by
            simp only [TopIsAlgebraicCondition, Option.elim, map_sub, map_one, map_mul, aeval_X, hAevalIdentity_4, hu]
          rw [hcon none] at h1
          intro h0
          rw [h0, mul_zero, sub_zero] at h1
          exact zero_ne_one h1
        obtain ⟨k', fr', E', selImpl, h, hW', hD', hne', hb, hhom, hspanImpl, hminImpl⟩ := mvPolynomialNeBoundedDegree hG hT hP hsB
          hgood f hf hsatImpl hc W hW hsizeInProof_2 D hD hDb ch hch boundedDegree_144 etaleInProof_14 isHomogeneousTotalDegree_4 etaleInProof_15 x' hx' hNeInProof
        let y : Idx := ⟨⟨(rep k', fr', E'), selImpl, h⟩, hRepIdentity_5 k', hW', hD', hb, hhom, hspanImpl⟩
        have hz := hcon (some (Sum.inr (eq y)))
        simp only [TopIsAlgebraicCondition, Option.elim, q, Sum.elim_inr, hAevalIdentity_4] at hz
        have hy : eq.symm (eq y) = y := eq.symm_apply_apply y
        have hvalImpl : Δ' (eq y) = ch (rep k') * D E' * W fr' * minor fr' selImpl * h := by
          simp only [Δ', chartImpl]
          rw [hy]
        rw [hvalImpl, hRepIdentity_8] at hz
        have hsplit : aeval x' (ch k' * D E' * W fr' * minor fr' selImpl * h) =
            aeval x' (ch k' * D E' * W fr') * aeval x' (h * minor fr' selImpl) := by
          simp only [map_mul]; ring
        rw [hsplit] at hz
        exact mul_ne_zero hne' hminImpl hz
    have hradImpl := mulMemIdeal_9 q u _ hnz
    have hJK : ∀ y ∈ Ideal.span (Set.range q), C (n : ℤ) * y ∈ P.idealIdentity_3 ⊔ Ideal.span (Set.range Δ) := by
      intro y hy
      have hle : Ideal.span (Set.range q) ≤ Submodule.comap (LinearMap.mulLeft (MvPolynomial P.CardCarrier ℤ)
          (C (n : ℤ) : MvPolynomial P.CardCarrier ℤ)) (P.idealIdentity_3 ⊔ Ideal.span (Set.range Δ)) := by
        rw [Ideal.span_le]
        rintro _ ⟨j, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulLeft_apply]
        cases j with
        | inl j => exact Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (hf j).1)
        | inr α =>
          show C (n : ℤ) * Δ' α ∈ _
          rw [← hΔ]
          exact Ideal.mem_sup_right (Ideal.subset_span ⟨α, rfl⟩)
      have := hle hy
      rwa [Submodule.mem_comap, LinearMap.mulLeft_apply] at this
    have h2 := mulMemRadical hJK hradImpl
    obtain ⟨q0, hq0Impl⟩ := Nat.factorial_dvd_factorial (h7 ▸ hBA : G (G^[6] B) ≤ A)
    refine Ideal.mem_radical_of_pow_mem (m := a₀ + 1) ?_
    have e1 : (C (A ! : ℤ) * u) ^ (a₀ + 1) =
        (C (q0 : ℤ) * u ^ a₀) * (C (n : ℤ) * (C (((G (G^[6] B))! : ℕ) : ℤ) * u)) := by
      simp only [n]
      rw [hq0Impl]
      push_cast
      simp only [map_mul, map_pow]
      ring
    rw [e1]
    exact Ideal.mul_mem_left _ _ h2
  · intro α
    refine ⟨fun i => ⟨_, rfl⟩, n, Δ' α, ⟨a₀, pow_dvd_pow_of_dvd (Nat.factorial_dvd_factorial hPowEqHcast) _⟩, rfl,
      boundedDegree ((hitImpl (by norm_num)).trans hPowIdentity_567) (hBoundedDegreeEqBy_12 α), (dvd_mul_left _ _).mul_right _, fun j => ?_⟩
    have hmem := (eq.symm α).2.2.2.2.2.2 (f j) (Ideal.subset_span ⟨j, rfl⟩)
    have e1 : Δ' α * f j = (ch (chartImpl α).1 * D (chartImpl α).2.2 * W (chartImpl α).2.1 *
        minor (chartImpl α).2.1 (eq.symm α).1.2.1) * ((eq.symm α).1.2.2 * f j) := by
      simp only [Δ']
      ring
    rw [e1]
    exact Ideal.mul_mem_left _ _ hmem

end Arithmetic.AbelianHeights.SizedThetaPresentations
