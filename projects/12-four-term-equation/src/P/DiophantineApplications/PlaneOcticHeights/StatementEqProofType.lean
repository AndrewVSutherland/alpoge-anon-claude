import P.DiophantineApplications.PlaneOcticHeights.ExpInjWithZero
import P.DiophantineApplications.PlaneOcticHeights.ArithmeticCondition

noncomputable section

namespace Arithmetic.PlaneOctic

open NumberField IsDedekindDomain Height Module Arithmetic.LevelSeven Arithmetic.LevelSeven.Field Arithmetic.PadicValuationGraphs Arithmetic.TwoAdicEighthPowers

namespace powGt_43

theorem algebraMapIdentity_9 {k : Type} [Field k] [CharZero k] (S : Set k) (hS : S.Countable) :
    Nonempty (Subfield.closure S →+* ℂ) := by
  set mvPolynomialInProof := Subfield.closure S
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℤ mvPolynomialInProof
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis ℤ ℂ
  have hk0Impl : Cardinal.mk mvPolynomialInProof ≤ Cardinal.aleph0 :=
    (Subfield.cardinalMk_closure_le_max S).trans (max_le hS.le_aleph0 le_rfl)
  have hC : Cardinal.mk ℂ = Cardinal.mk t :=
    IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht (by simp)
      (by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum)
  have hst : Cardinal.mk s ≤ Cardinal.mk t := by
    rw [← hC, Cardinal.mk_complex]
    exact ((Cardinal.mk_set_le s).trans hk0Impl).trans Cardinal.aleph0_lt_continuum.le
  obtain ⟨j⟩ := hst
  have hind : AlgebraicIndependent ℤ (fun x : s => (j x : ℂ)) := ht.1.comp _ j.injective
  let R := Algebra.adjoin ℤ (Set.range (Subtype.val : s → mvPolynomialInProof))
  let g : R →+* ℂ := ((MvPolynomial.aeval fun x : s => (j x : ℂ)).comp
    hs.1.aevalEquiv.symm.toAlgHom).toRingHom
  have hg : Function.Injective g :=
    Function.Injective.comp (f := hs.1.aevalEquiv.symm) hind hs.1.aevalEquiv.symm.injective
  let _ : Algebra R ℂ := g.toAlgebra
  have : Module.IsTorsionFree R ℂ := by
    refine Module.IsTorsionFree.of_smul_eq_zero fun r m h => ?_
    rw [Algebra.smul_def, mul_eq_zero] at h
    rcases h with h | h
    · exact Or.inl (hg (by rw [map_zero]; exact h))
    · exact Or.inr h
  have : Module.IsTorsionFree R mvPolynomialInProof := by
    refine Module.IsTorsionFree.of_smul_eq_zero fun r m h => ?_
    rw [Algebra.smul_def, mul_eq_zero] at h
    rcases h with h | h
    · exact Or.inl (Subtype.ext (by simpa using h))
    · exact Or.inr h
  have : Algebra.IsAlgebraic R mvPolynomialInProof := hs.isAlgebraic
  exact ⟨(IsAlgClosed.lift (R := R) (S := mvPolynomialInProof) (M := ℂ)).toRingHom⟩

open Polynomial IntermediateField

def ev {mvPolynomialInProof K : Type} [Field mvPolynomialInProof] [Field K] (σ : mvPolynomialInProof →+* K) (t y : K) : mvPolynomialInProof[X][X] →+* K :=
  eval₂RingHom (eval₂RingHom σ t) y

def ValuationCondition {mvPolynomialInProof K : Type} [Field mvPolynomialInProof] [Field K] (σ : mvPolynomialInProof →+* K) (t y : K) (pairIdentity : mvPolynomialInProof[X]) : Prop :=
  y ^ 2 = pairIdentity.eval₂ σ t ∧ ∀ A B : mvPolynomialInProof[X], A.eval₂ σ t + B.eval₂ σ t * y = 0 → A = 0 ∧ B = 0

theorem pairIdentityLeOne {mvPolynomialInProof : Type} [Field mvPolynomialInProof] (pairIdentity : mvPolynomialInProof[X]) (G : mvPolynomialInProof[X][X]) :
    (G %ₘ (X ^ 2 - C pairIdentity)).natDegree ≤ 1 := by
  have hm : (X ^ 2 - C pairIdentity : mvPolynomialInProof[X][X]).Monic := monic_X_pow_sub_C _ two_ne_zero
  have h1 : (X ^ 2 - C pairIdentity : mvPolynomialInProof[X][X]) ≠ 1 := by
    intro h
    have := congrArg natDegree h
    rw [natDegree_X_pow_sub_C, natDegree_one] at this
    exact two_ne_zero this
  have := natDegree_modByMonic_lt G hm h1
  rw [natDegree_X_pow_sub_C] at this
  omega

theorem optionEquivLeftEqAeval {mvPolynomialInProof K : Type} [Field mvPolynomialInProof] [Field K] {σ : mvPolynomialInProof →+* K} {t y : K} {pairIdentity : mvPolynomialInProof[X]}
    (hy : y ^ 2 = pairIdentity.eval₂ σ t) (G : mvPolynomialInProof[X][X]) :
    ev σ t y G = ((G %ₘ (X ^ 2 - C pairIdentity)).coeff 0).eval₂ σ t +
      ((G %ₘ (X ^ 2 - C pairIdentity)).coeff 1).eval₂ σ t * y := by
  have hm : (X ^ 2 - C pairIdentity : mvPolynomialInProof[X][X]).Monic := monic_X_pow_sub_C _ two_ne_zero
  have hq : ev σ t y (X ^ 2 - C pairIdentity) = 0 := by simp [ev, hy]
  have hG : ev σ t y G = ev σ t y (G %ₘ (X ^ 2 - C pairIdentity)) := by
    conv_lhs => rw [← modByMonic_add_div G (X ^ 2 - C pairIdentity)]
    rw [map_add, map_mul, hq, zero_mul, add_zero]
  rw [hG]
  conv_lhs => rw [eq_X_add_C_of_natDegree_le_one (pairIdentityLeOne pairIdentity G)]
  simp only [ev, map_add, map_mul, coe_eval₂RingHom, eval₂_C, eval₂_X]
  ring

theorem pairIdentityIff {mvPolynomialInProof K : Type} [Field mvPolynomialInProof] [Field K] {σ : mvPolynomialInProof →+* K} {t y : K} {pairIdentity : mvPolynomialInProof[X]}
    (h : ValuationCondition σ t y pairIdentity) (G : mvPolynomialInProof[X][X]) : ev σ t y G = 0 ↔ G %ₘ (X ^ 2 - C pairIdentity) = 0 := by
  rw [optionEquivLeftEqAeval h.1]
  constructor
  · intro h0
    obtain ⟨hA, hB⟩ := h.2 _ _ h0
    rw [eq_X_add_C_of_natDegree_le_one (pairIdentityLeOne pairIdentity G), hA, hB]
    simp
  · intro h0
    simp [h0]

theorem statement_eq_proof_type {mvPolynomialInProof K K' : Type} [Field mvPolynomialInProof] [Field K] [Field K'] {σ : mvPolynomialInProof →+* K} {t y : K}
    {σ' : mvPolynomialInProof →+* K'} {t' y' : K'} {pairIdentity : mvPolynomialInProof[X]} (h : ValuationCondition σ t y pairIdentity) (h' : ValuationCondition σ' t' y' pairIdentity)
    (G : mvPolynomialInProof[X][X]) : ev σ t y G = 0 ↔ ev σ' t' y' G = 0 := by
  rw [pairIdentityIff h, pairIdentityIff h']

theorem pEqZero {k K : Type} [Field k] [Field K] [Algebra k K] {f : k[X]} {t y : K}
    (h : PadicValuationGraphs.TranscendentalAevalCondition f t y) (A B : k[X]) (hAB : aeval t A + aeval t B * y = 0) :
    A = 0 ∧ B = 0 := by
  obtain ⟨ht, intermediateFieldAdjoin_54, -, h2⟩ := h
  have hB : B = 0 := by
    by_contra hB
    have hb : aeval t B ≠ 0 := fun h0 => ht ⟨B, hB, h0⟩
    have hmem : ∀ P : k[X], aeval t P ∈ k⟮t⟯ := fun P =>
      IntermediateField.algebra_adjoin_le_adjoin k {t} (aeval_mem_adjoin_singleton k t)
    have hy : y ∈ k⟮t⟯ := by
      have : y = -(aeval t A) / aeval t B := by
        field_simp
        linear_combination hAB
      rw [this]
      exact div_mem (neg_mem (hmem A)) (hmem B)
    have htop : k⟮t⟯ = ⊤ := by
      rw [← intermediateFieldAdjoin_54]
      refine le_antisymm (IntermediateField.adjoin_simple_le_iff.2
        (IntermediateField.mem_adjoin_pair_left k t y)) ?_
      refine IntermediateField.adjoin_le_iff.2 ?_
      intro z hz
      rcases hz with rfl | hz
      · exact IntermediateField.mem_adjoin_simple_self k z
      · rw [Set.mem_singleton_iff.1 hz]; exact hy
    have := IntermediateField.finrank_eq_one_iff_eq_top.2 htop
    omega
  subst hB
  refine ⟨?_, rfl⟩
  by_contra hA
  exact ht ⟨A, hA, by simpa using hAB⟩

theorem valuationConditionAlgebraMap {mvPolynomialInProof k K : Type} [Field mvPolynomialInProof] [Field k] [Field K] [Algebra k K] {f : k[X]} {t y : K}
    (h : PadicValuationGraphs.TranscendentalAevalCondition f t y) (φ : mvPolynomialInProof →+* k) (pairIdentity : mvPolynomialInProof[X]) (hf : pairIdentity.map φ = f) :
    ValuationCondition ((algebraMap k K).comp φ) t y pairIdentity := by
  refine ⟨?_, fun A B hAB => ?_⟩
  · rw [h.2.2.1, ← hf, aeval_def, eval₂_map]
  · rw [← eval₂_map, ← eval₂_map, ← aeval_def, ← aeval_def] at hAB
    obtain ⟨hA, hB⟩ := pEqZero h _ _ hAB
    exact ⟨(Polynomial.map_eq_zero_iff φ.injective).1 hA,
      (Polynomial.map_eq_zero_iff φ.injective).1 hB⟩

theorem aevalIdentity_11 {mvPolynomialInProof k K : Type} [Field mvPolynomialInProof] [Field k] [Field K] (τ : k →+* K) (φ : mvPolynomialInProof →+* k)
    (t y : K) (G : mvPolynomialInProof[X][X]) : ev τ t y (G.map (mapRingHom φ)) = ev (τ.comp φ) t y G := by
  simp only [ev, coe_eval₂RingHom, eval₂_map]
  congr 1
  ext P
  · simp
  · simp

theorem mapSubMapAddGt {R S : Type} [CommRing R] [CommRing S] (g : R →+* S) (u : Fin 4 → R) :
    planeOctic (fun i => g (u i)) = g (planeOctic u) := by
  simp only [planeOctic, octicQuartic, map_sub, map_add, map_mul, map_pow, map_ofNat]

theorem mulEqPow_75 {R : Type} [CommRing R] (c : R) (u : Fin 4 → R) :
    planeOctic (fun i => c * u i) = c ^ 8 * planeOctic u := by
  simp only [planeOctic, octicQuartic]
  ring

theorem evalIff {k L : Type} [Field k] [Field L] [Algebra k L] (N : ℕ) (a b : Fin 4 → L) (lam : L)
    (hl : lam ≠ 0) (hab : ∀ i, a i = lam * b i) :
    (IsNonconstantTuple k a → IsNonconstantTuple k b) ∧ ((IsNondegenerateZeroSum fun i => a i ^ N) → IsNondegenerateZeroSum fun i => b i ^ N) ∧
      ((IsOnOctic fun i => b i ^ N) → IsOnOctic fun i => a i ^ N) := by
  have hN : lam ^ N ≠ 0 := pow_ne_zero _ hl
  have hp : ∀ i, a i ^ N = lam ^ N * b i ^ N := fun i => by rw [hab, mul_pow]
  refine ⟨fun ⟨i, j, h⟩ => ⟨i, j, ?_⟩, fun ⟨h1, h2, h3⟩ => ⟨?_, ?_, ?_⟩, fun ⟨j, h⟩ => ⟨j, ?_⟩⟩
  · by_cases hb : b j = 0
    · exfalso
      apply h
      rw [hab j, hb, mul_zero, div_zero]
      exact isAlgebraic_zero
    · rwa [hab i, hab j, mul_div_mul_left _ _ hl] at h
  · have : ∑ i, a i ^ N = lam ^ N * ∑ i, b i ^ N := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => hp i
    rw [this] at h1
    exact (mul_eq_zero.1 h1).resolve_left hN
  · intro i hi
    apply h2 i
    beta_reduce at hi ⊢
    rw [hp, hi, mul_zero]
  · intro i j hij hs
    apply h3 i j hij
    beta_reduce at hs ⊢
    rw [hp, hp, ← mul_add, hs, mul_zero]
  · have : (fun i => a i ^ N) ∘ pairSwap j =
        fun i => lam ^ N * ((fun i => b i ^ N) ∘ pairSwap j) i := by
      ext i
      simp [hp]
    rw [this, mulEqPow_75, h, mul_zero]

theorem transfer {mvPolynomialInProof k L L' R : Type} [Field mvPolynomialInProof] [Field k] [Field L] [Algebra k L] [Field L']
    [Algebra ℂ L'] [CommRing R] [Algebra mvPolynomialInProof R] (φ : R →+* L) (ψ : R →+* L') (σ : mvPolynomialInProof →+* k)
    (e : mvPolynomialInProof →+* ℂ) (hφ : ∀ c, φ (algebraMap mvPolynomialInProof R c) = algebraMap k L (σ c))
    (hψ : ∀ c, ψ (algebraMap mvPolynomialInProof R c) = algebraMap ℂ L' (e c))
    (hkerImpl : ∀ r, φ r = 0 ↔ ψ r = 0)
    (hlinImpl : ∀ r s (c : ℂ), ψ s ≠ 0 → ψ r = algebraMap ℂ L' c * ψ s → ∃ c0, c = e c0)
    (hC : IsCurveFunctionField ℂ L') (hg : functionFieldGenus ℂ L' ≤ 1) (hP : GenusCondition_9 ℂ) (N : ℕ) (hN : 7 ≤ N)
    (α : Fin 4 → R) (hm : IsNonconstantTuple k fun i => φ (α i)) (hp : IsNondegenerateZeroSum fun i => φ (α i) ^ N) :
    IsOnOctic fun i => φ (α i) ^ N := by
  have hk : ∀ r r', φ r = φ r' ↔ ψ r = ψ r' := fun r r' => by
    rw [← sub_eq_zero, ← map_sub, hkerImpl, map_sub, sub_eq_zero]
  obtain ⟨h1, h2, h3⟩ := hp
  have hp' : IsNondegenerateZeroSum fun i => ψ (α i) ^ N := by
    refine ⟨?_, fun i hi => h2 i ?_, fun i j hij hs => h3 i j hij ?_⟩
    · have : φ (∑ i, α i ^ N) = 0 := by simpa using h1
      simpa using (hkerImpl _).1 this
    · have : ψ (α i ^ N) = 0 := by simpa using hi
      simpa using (hkerImpl _).2 this
    · have : ψ (α i ^ N + α j ^ N) = 0 := by simpa using hs
      simpa using (hkerImpl _).2 this
  have hm' : IsNonconstantTuple ℂ fun i => ψ (α i) := by
    obtain ⟨i, j, hij⟩ := hm
    refine ⟨i, j, fun halg => hij ?_⟩
    obtain ⟨c, hc⟩ := hC.2 _ halg
    have hj : ψ (α j) ≠ 0 := fun h0 =>
      hp'.2.1 j (by beta_reduce; rw [h0]; exact zero_pow (by omega))
    have hr : ψ (α i) = algebraMap ℂ L' c * ψ (α j) := by rw [hc, div_mul_cancel₀ _ hj]
    obtain ⟨c0, rfl⟩ := hlinImpl _ _ _ hj hr
    have : ψ (α i) = ψ (algebraMap mvPolynomialInProof R c0 * α j) := by rw [map_mul, hψ, hr]
    rw [← hk, map_mul, hφ] at this
    have hj' : φ (α j) ≠ 0 := fun h0 => h2 j (by beta_reduce; rw [h0]; exact zero_pow (by omega))
    beta_reduce
    rw [this, mul_div_cancel_right₀ _ hj']
    exact isAlgebraic_algebraMap _
  obtain ⟨j, hj⟩ := hP L' N (fun i => ψ (α i)) hN hC hg hm' hp'
  refine ⟨j, ?_⟩
  have key : ∀ {S : Type} [CommRing S] (g : R →+* S), planeOctic ((fun i => g (α i) ^ N) ∘ pairSwap j) =
      g (planeOctic ((fun i => α i ^ N) ∘ pairSwap j)) := by
    intro S _ g
    rw [← mapSubMapAddGt]
    congr 1
    ext i
    simp
  rw [key] at hj ⊢
  exact (hkerImpl _).2 hj

theorem aevalEqZero_4 {mvPolynomialInProof : Type} [Field mvPolynomialInProof] (e : mvPolynomialInProof →+* ℂ) (P Q : mvPolynomialInProof[X]) (c : ℂ) (hQ : Q ≠ 0)
    (h : P.map e = C c * Q.map e) : ∃ c0, c = e c0 := by
  obtain ⟨n, hn⟩ : ∃ n, Q.coeff n ≠ 0 := by
    by_contra h'
    exact hQ (Polynomial.ext fun n => by simpa using not_exists_not.1 h' n)
  refine ⟨P.coeff n / Q.coeff n, ?_⟩
  have := congrArg (fun p => p.coeff n) h
  simp only [coeff_map, coeff_C_mul] at this
  rw [map_div₀, this, mul_div_cancel_right₀ _ ((map_ne_zero e).2 hn)]

theorem natDegreeNeEval {mvPolynomialInProof L' : Type} [Field mvPolynomialInProof] [Field L'] [Algebra ℂ L'] (e : mvPolynomialInProof →+* ℂ) (pairIdentity : mvPolynomialInProof[X])
    {t' y' : L'} (hD : PadicValuationGraphs.TranscendentalAevalCondition (pairIdentity.map e) t' y') (r s : mvPolynomialInProof[X][X]) (c : ℂ)
    (hs : ev ((algebraMap ℂ L').comp e) t' y' s ≠ 0)
    (h : ev ((algebraMap ℂ L').comp e) t' y' r =
      algebraMap ℂ L' c * ev ((algebraMap ℂ L').comp e) t' y' s) : ∃ c0, c = e c0 := by
  have hy : y' ^ 2 = pairIdentity.eval₂ ((algebraMap ℂ L').comp e) t' := (valuationConditionAlgebraMap hD e pairIdentity rfl).1
  rw [optionEquivLeftEqAeval hy] at h hs
  rw [optionEquivLeftEqAeval hy] at h
  generalize (r %ₘ (X ^ 2 - C pairIdentity)).coeff 0 = A1 at h
  generalize (r %ₘ (X ^ 2 - C pairIdentity)).coeff 1 = B1Impl at h
  generalize (s %ₘ (X ^ 2 - C pairIdentity)).coeff 0 = A2 at h hs
  generalize (s %ₘ (X ^ 2 - C pairIdentity)).coeff 1 = B2Impl at h hs
  simp only [← eval₂_map, ← aeval_def] at h hs
  have := pEqZero hD (A1.map e - C c * A2.map e) (B1Impl.map e - C c * B2Impl.map e) (by
    simp only [map_sub, map_mul, aeval_C]
    linear_combination h)
  by_cases hA : A2 = 0
  · have hB : B2Impl ≠ 0 := by
      rintro rfl
      apply hs
      simp [hA]
    exact aevalEqZero_4 e B1Impl B2Impl c hB (sub_eq_zero.1 this.2)
  · exact aevalEqZero_4 e A1 A2 c hA (sub_eq_zero.1 this.1)

theorem genusLePairIdentity {mvPolynomialInProof : Type} [Field mvPolynomialInProof] (e : mvPolynomialInProof →+* ℂ) (pairIdentity : mvPolynomialInProof[X]) (hsq : Squarefree (pairIdentity.map e))
    (hdegImpl : (pairIdentity.map e).natDegree = 3) (polynomialEval_20 : CharZeroTrdegCondition) (hAnalyticAtLeMax : UniformlyEncardCondition) :
    ∃ (L' : Type) (_ : Field L') (_ : Algebra ℂ L') (t' y' : L'), IsCurveFunctionField ℂ L' ∧
      functionFieldGenus ℂ L' ≤ 1 ∧ PadicValuationGraphs.TranscendentalAevalCondition (pairIdentity.map e) t' y' := by
  obtain ⟨L', _, _, t', y', hC, hD⟩ := hAnalyticAtLeMax ℂ (pairIdentity.map e) hsq (by omega)
  refine ⟨L', _, _, t', y', hC, ?_, hD⟩
  rw [polynomialEval_20 ℂ L' (pairIdentity.map e) t' y' hsq (by omega) hD, hdegImpl]

theorem countableLeIntermediateField {k L : Type} [Field k] [Field L] [Algebra k L] (t y : L) (z : L)
    (hz : z ∈ Algebra.adjoin k {t, y}) : ∃ G : k[X][X], z = ev (algebraMap k L) t y G := by
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | hx
    · exact ⟨C X, by simp [ev]⟩
    · rw [Set.mem_singleton_iff.1 hx]
      exact ⟨X, by simp [ev]⟩
  | algebraMap r => exact ⟨C (C r), by simp [ev]⟩
  | add x y' _ _ hx hy =>
    obtain ⟨G, rfl⟩ := hx
    obtain ⟨H, rfl⟩ := hy
    exact ⟨G + H, by rw [map_add]⟩
  | mul x y' _ _ hx hy =>
    obtain ⟨G, rfl⟩ := hx
    obtain ⟨H, rfl⟩ := hy
    exact ⟨G * H, by rw [map_mul]⟩

theorem xEqAlgebraMap_2 {k L : Type} [Field k] [Field L] [Algebra k L] {f : k[X]} {t y : L}
    (hD : PadicValuationGraphs.TranscendentalAevalCondition f t y) (x : L) : ∃ G D : k[X][X],
      x = ev (algebraMap k L) t y G / ev (algebraMap k L) t y D := by
  have hx : x ∈ k⟮t, y⟯ := by rw [hD.2.1]; trivial
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hx
  obtain ⟨G, rfl⟩ := countableLeIntermediateField t y r hr
  obtain ⟨D, rfl⟩ := countableLeIntermediateField t y s hs
  exact ⟨G, D, rfl⟩

theorem finrankEqWithTop {A L : Type} [CommRing A] [Field L] (g : A →+* L) (a : Fin 4 → L)
    (h0 : ∀ i, a i ≠ 0) (hr : ∀ i, ∃ r s, a i = g r / g s) :
    ∃ (lam : L) (G : Fin 4 → A), lam ≠ 0 ∧ ∀ i, a i = lam * g (G i) := by
  choose r s hrs using hr
  have hs : ∀ i, g (s i) ≠ 0 := fun i h => h0 i (by rw [hrs i, h, div_zero])
  have hP : ∀ i, ∏ j ∈ Finset.univ.erase i, g (s j) ≠ 0 := fun i =>
    Finset.prod_ne_zero_iff.2 fun j _ => hs j
  refine ⟨(∏ j, g (s j))⁻¹, fun i => r i * ∏ j ∈ Finset.univ.erase i, s j,
    inv_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => hs j), fun i => ?_⟩
  rw [hrs i, map_mul, map_prod, ← Finset.mul_prod_erase Finset.univ (fun j => g (s j))
    (Finset.mem_univ i)]
  have := hs i
  have := hP i
  field_simp

theorem mvPolynomialEqP_10 {k : Type} [Field k] (mvPolynomialInProof : Subfield k) (P : k[X]) (h : ∀ n, P.coeff n ∈ mvPolynomialInProof) :
    ∃ P0 : mvPolynomialInProof[X], P0.map mvPolynomialInProof.subtype = P := by
  have : P ∈ lifts mvPolynomialInProof.subtype := (lifts_iff_coeff_lifts _).2 fun n => ⟨⟨_, h n⟩, rfl⟩
  exact (mem_lifts _).1 this

theorem mapRingHomEqG {k : Type} [Field k] (mvPolynomialInProof : Subfield k) (G : k[X][X])
    (h : ∀ n m, (G.coeff n).coeff m ∈ mvPolynomialInProof) :
    ∃ EvalEvalCondition : mvPolynomialInProof[X][X], EvalEvalCondition.map (mapRingHom mvPolynomialInProof.subtype) = G := by
  have : G ∈ lifts (mapRingHom mvPolynomialInProof.subtype) := (lifts_iff_coeff_lifts _).2 fun n => by
    obtain ⟨P, hP⟩ := mvPolynomialEqP_10 mvPolynomialInProof (G.coeff n) (h n)
    exact ⟨P, hP⟩
  exact (mem_lifts _).1 this

theorem powGt_90 (polynomialEval_20 : CharZeroTrdegCondition) (hAnalyticAtLeMax : UniformlyEncardCondition) (hPCImpl : GenusCondition_9 ℂ) {k L : Type} [Field k]
    [CharZero k] [Field L] [Algebra k L] (N : ℕ) (a : Fin 4 → L) (hN : 7 ≤ N) (f : k[X])
    (t y : L) (hsq : Squarefree f) (hdegImpl : f.natDegree = 3) (hD : PadicValuationGraphs.TranscendentalAevalCondition f t y)
    (hm : IsNonconstantTuple k a) (hp : IsNondegenerateZeroSum fun i => a i ^ N) : IsOnOctic fun i => a i ^ N := by
  have h0 : ∀ i, a i ≠ 0 := fun i hi =>
    hp.2.1 i (by beta_reduce; rw [hi]; exact zero_pow (by omega))
  obtain ⟨lam, G, hl, hG⟩ := finrankEqWithTop (ev (algebraMap k L) t y) a h0 (fun i => xEqAlgebraMap_2 hD (a i))
  set S : Set k := Set.range (fun p : Fin 4 × ℕ × ℕ => ((G p.1).coeff p.2.1).coeff p.2.2) ∪
    Set.range f.coeff
  have hS : S.Countable := (Set.countable_range _).union (Set.countable_range _)
  set mvPolynomialInProof := Subfield.closure S
  obtain ⟨e⟩ := algebraMapIdentity_9 S hS
  have hmem : ∀ x ∈ S, x ∈ mvPolynomialInProof := fun x hx => Subfield.subset_closure hx
  choose EvalEvalCondition hG0Impl using fun i =>
    mapRingHomEqG mvPolynomialInProof (G i) fun n m => hmem _ (Set.mem_union_left _ ⟨(i, n, m), rfl⟩)
  obtain ⟨pairIdentity, rEqZero⟩ := mvPolynomialEqP_10 mvPolynomialInProof f fun n => hmem _ (Set.mem_union_right _ ⟨n, rfl⟩)
  have hsep : pairIdentity.Separable := (separable_map mvPolynomialInProof.subtype).1
    (rEqZero ▸ PerfectField.separable_iff_squarefree.2 hsq)
  have hSquarefreeEqSeparableMap : Squarefree (pairIdentity.map e) := ((separable_map e).2 hsep).squarefree
  have hPairIdentityEqNatDegreeXPowSubC : (pairIdentity.map e).natDegree = 3 := by
    rw [natDegree_map, ← natDegree_map mvPolynomialInProof.subtype, rEqZero, hdegImpl]
  obtain ⟨L', _, _, t', y', hC, hg, hD'⟩ := genusLePairIdentity e pairIdentity hSquarefreeEqSeparableMap hPairIdentityEqNatDegreeXPowSubC polynomialEval_20 hAnalyticAtLeMax
  have hgood := valuationConditionAlgebraMap hD mvPolynomialInProof.subtype pairIdentity rEqZero
  have hINeRange := valuationConditionAlgebraMap hD' e pairIdentity rfl
  have hb : ∀ i, a i = lam * ev ((algebraMap k L).comp mvPolynomialInProof.subtype) t y (EvalEvalCondition i) := fun i => by
    rw [hG i, ← hG0Impl i, aevalIdentity_11]
  obtain ⟨s1, s2, s3Impl⟩ := evalIff (k := k) N a _ lam hl hb
  refine s3Impl (transfer (ev ((algebraMap k L).comp mvPolynomialInProof.subtype) t y)
    (ev ((algebraMap ℂ L').comp e) t' y') mvPolynomialInProof.subtype e ?_ ?_ (statement_eq_proof_type hgood hINeRange) (natDegreeNeEval e pairIdentity hD')
    hC hg hPCImpl N hN EvalEvalCondition (s1 hm) (s2 hp))
  · intro c
    simp [ev, Polynomial.algebraMap_apply]
  · intro c
    simp [ev, Polynomial.algebraMap_apply]

theorem powGt_80 (polynomialEval_20 : CharZeroTrdegCondition) (hAnalyticAtLeMax : UniformlyEncardCondition) (hPCImpl : GenusCondition_9 ℂ) {k L : Type} [Field k]
    [CharZero k] [Field L] [Algebra k L] (N : ℕ) (a : Fin 4 → L) (hN : 7 ≤ N) (t : L)
    (ht : k⟮t⟯ = ⊤) (hm : IsNonconstantTuple k a) (hp : IsNondegenerateZeroSum fun i => a i ^ N) :
    IsOnOctic fun i => a i ^ N := by
  have h0 : ∀ i, a i ≠ 0 := fun i hi =>
    hp.2.1 i (by beta_reduce; rw [hi]; exact zero_pow (by omega))
  have hinImpl : ∀ x : L, x ∈ k⟮t⟯ := fun x => by rw [ht]; trivial
  have htrImpl : Transcendental k t := by
    intro halg
    have := IntermediateField.isAlgebraic_adjoin_simple halg.isIntegral
    obtain ⟨i, j, hij⟩ := hm
    apply hij
    exact IntermediateField.isAlgebraic_iff.1
      (Algebra.IsAlgebraic.isAlgebraic (⟨_, hinImpl (a i / a j)⟩ : k⟮t⟯))
  have hrep : ∀ i, ∃ r s : k[X], a i = eval₂RingHom (algebraMap k L) t r /
      eval₂RingHom (algebraMap k L) t s := fun i => by
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff k _).1 (hinImpl (a i))
    exact ⟨r, s, by rw [hrs, aeval_def, aeval_def]; rfl⟩
  obtain ⟨lam, G, hl, hG⟩ := finrankEqWithTop (eval₂RingHom (algebraMap k L) t) a h0 hrep
  set S : Set k := Set.range (fun p : Fin 4 × ℕ => (G p.1).coeff p.2)
  have hS : S.Countable := Set.countable_range _
  set mvPolynomialInProof := Subfield.closure S
  obtain ⟨e⟩ := algebraMapIdentity_9 S hS
  choose EvalEvalCondition hG0Impl using fun i => mvPolynomialEqP_10 mvPolynomialInProof (G i) fun n => Subfield.subset_closure ⟨(i, n), rfl⟩
  set pairIdentity : mvPolynomialInProof[X] := X ^ 3 - C 1
  have hfC : pairIdentity.map e = X ^ 3 - C 1 := by simp [pairIdentity]
  have hSquarefreeEqSeparableMap : Squarefree (pairIdentity.map e) := by
    rw [hfC]
    exact (separable_X_pow_sub_C (1 : ℂ) (by norm_num) one_ne_zero).squarefree
  have hPairIdentityEqNatDegreeXPowSubC : (pairIdentity.map e).natDegree = 3 := by rw [hfC, natDegree_X_pow_sub_C]
  obtain ⟨L', _, _, t', y', hC, hg, hD'⟩ := genusLePairIdentity e pairIdentity hSquarefreeEqSeparableMap hPairIdentityEqNatDegreeXPowSubC polynomialEval_20 hAnalyticAtLeMax
  have hINeRange := valuationConditionAlgebraMap hD' e pairIdentity rfl
  let φ : mvPolynomialInProof[X] →+* L := eval₂RingHom ((algebraMap k L).comp mvPolynomialInProof.subtype) t
  let ψ : mvPolynomialInProof[X] →+* L' := eval₂RingHom ((algebraMap ℂ L').comp e) t'
  have hb : ∀ i, a i = lam * φ (EvalEvalCondition i) := fun i => by
    rw [hG i, ← hG0Impl i]
    simp [φ, eval₂_map]
  have hkerImpl : ∀ r, φ r = 0 ↔ ψ r = 0 := by
    intro r
    have h1 : φ r = 0 ↔ r = 0 := by
      constructor
      · intro h
        by_contra hr
        apply htrImpl
        refine ⟨r.map mvPolynomialInProof.subtype, (Polynomial.map_ne_zero_iff mvPolynomialInProof.subtype.injective).2 hr, ?_⟩
        rw [aeval_def, eval₂_map]
        exact h
      · rintro rfl
        simp
    have h2 : ψ r = 0 ↔ r = 0 := by
      constructor
      · intro h
        exact (hINeRange.2 r 0 (by simpa [ψ] using h)).1
      · rintro rfl
        simp
    rw [h1, h2]
  have hlinImpl : ∀ r s (c : ℂ), ψ s ≠ 0 → ψ r = algebraMap ℂ L' c * ψ s → ∃ c0, c = e c0 :=
    fun r s c hs h => natDegreeNeEval e pairIdentity hD' (C r) (C s) c (by simpa [ev, ψ] using hs)
      (by simpa [ev, ψ] using h)
  obtain ⟨s1, s2, s3Impl⟩ := evalIff (k := k) N a _ lam hl hb
  exact s3Impl (transfer φ ψ mvPolynomialInProof.subtype e (fun c => by simp [φ]) (fun c => by simp [ψ]) hkerImpl hlinImpl
    hC hg hPCImpl N hN EvalEvalCondition (s1 hm) (s2 hp))

end powGt_43

theorem powGt_43 : FullCondition_5 := by
  intro finrankLog_3 polynomialEval_20 hAnalyticAtLeMax hPCImpl k _ _ _ L _ _ N a hN hPolynomialMembership hgen hm hp
  rcases finrankLog_3 k L hPolynomialMembership hgen with ⟨t, ht⟩ | ⟨f, t, y, hsq, hdegImpl, hD⟩
  · exact powGt_43.powGt_80 polynomialEval_20 hAnalyticAtLeMax hPCImpl N a hN t ht hm hp
  · exact powGt_43.powGt_90 polynomialEval_20 hAnalyticAtLeMax hPCImpl N a hN f t y hsq hdegImpl hD hm hp

end Arithmetic.PlaneOctic
