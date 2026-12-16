module
public import P.ThetaNullHeights.SizedThetaPresentations.RingHomKer2
public import P.ThetaNullHeights.SizedThetaPresentations.RingHomKer
public import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.SizedThetaPresentations

open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.EffectiveAlgebra Arithmetic.CharZeroOpensCondition Arithmetic.MatrixConditionSubmonoidSingleData Arithmetic.AbelianHeights Fintype
open scoped Nat

variable {g : ℕ}

section Laws

private theorem boundedDegree {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded g P) :
    Bounded g' P :=
  (boundedDegree_2 σ σ g g' P P).1 h hP

private theorem boundedDegreeMvPolynomial_55 {σ : Type} {g : ℕ} (m : ℕ) (hm : m ≤ 2 ^ g) :
    Bounded g (C (m : ℤ) : MvPolynomial σ ℤ) :=
  (boundedDegree_2 σ σ g g 0 0).2.2.2.1 m (by simpa using hm)

private theorem boundedDegreeMvPolynomial_2 {σ : Type} (g : ℕ) : Bounded g (1 : MvPolynomial σ ℤ) := by
  simpa using boundedDegreeMvPolynomial_55 (σ := σ) (g := g) 1 Nat.one_le_two_pow

private theorem boundedDegree_25 {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded g P)
    (hQ : Bounded g' Q) : Bounded (g + g') (P * Q) :=
  (boundedDegree_2 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem boundedDegree_28 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded g P) (k : ℕ) :
    Bounded (k * g) (P ^ k) :=
  (boundedDegree_2 σ σ g g P P).2.2.2.2.2.2.2.1 hP k

private theorem boundedDegreeMembership_7 {σ τ : Type} {g : ℕ} (S : Finset τ) (f : τ → MvPolynomial σ ℤ)
    (hf : ∀ j ∈ S, Bounded g (f j)) : Bounded (g + S.card) (∑ j ∈ S, f j) :=
  ((boundedDegree_2 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 S f hf).1

private theorem boundedDegreeCard_23 {σ τ : Type} [Fintype τ] [DecidableEq τ] {g : ℕ}
    (M : Matrix τ τ (MvPolynomial σ ℤ)) (hM : ∀ a b, Bounded g (M a b)) :
    Bounded (Fintype.card τ * (g + Fintype.card τ)) M.det :=
  (boundedDegree_2 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M hM

private theorem algOfSize {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : AlgOfSize g y x)
    (hle : g ≤ g') : AlgOfSize g' y x := by
  obtain ⟨P, hP, hb, he⟩ := h
  exact ⟨P, hP, boundedDegree hle hb, he⟩

private theorem mvPolynomialIdentity_7 {R S Λ : Type} [CommRing R] [CommRing S] (f : R →+* S) (w : Λ → R)
    (P : MvPolynomial Λ ℤ) : f (aeval w P) = aeval (fun l => f (w l)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p l hp => simp [hp]

end Laws

section CoeffCondition

variable {G : ℕ → ℕ} (hG : ValuationCondition G) (s : ℕ)
include hG

private theorem powBoundInProof_278 {i x : ℕ} (h : x ≤ (G^[i] s + 2) ^ (G^[i] s + 2)) : x ≤ G^[i + 1] s := by
  rw [Function.iterate_succ_apply']
  exact h.trans (hG.2 _)

private theorem powBoundInProof_6 {i j : ℕ} (hij : i ≤ j) : G^[i] s ≤ G^[j] s := by
  induction hij with
  | refl => exact le_rfl
  | step _ ih =>
    refine ih.trans (powBoundInProof_278 hG s ?_)
    exact (Nat.le_add_right _ 2).trans (Nat.le_self_pow (by omega) _)

private theorem xLePow_4 {i j x : ℕ} (hx : x ≤ G^[i] s) (hij : i ≤ j) : x ≤ G^[j] s :=
  hx.trans (powBoundInProof_6 hG s hij)

private theorem powLeMax_4 {i x y : ℕ} (hx : x ≤ G^[i] s) (hy : y ≤ G^[i] s) : x ^ y ≤ G^[i + 1] s :=
  powBoundInProof_278 hG s ((Nat.pow_le_pow_left (by omega) y).trans (Nat.pow_le_pow_right (by omega) (by omega)))

private theorem xLePow_46 {i x : ℕ} (hx : x ≤ (G^[i] s + 2) ^ 2) : x ≤ G^[i + 1] s :=
  powBoundInProof_278 hG s (hx.trans (Nat.pow_le_pow_right (by omega) (by omega)))

private theorem addLeMax {i x y : ℕ} (hx : x ≤ G^[i] s) (hy : y ≤ G^[i] s) : x + y ≤ G^[i + 1] s :=
  xLePow_46 hG s (by nlinarith)

private theorem mulLeMax_2 {i x y : ℕ} (hx : x ≤ G^[i] s) (hy : y ≤ G^[i] s) : x * y ≤ G^[i + 1] s :=
  xLePow_46 hG s (by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega))

private theorem powBoundInProof_1938 {i x : ℕ} (hx : x ≤ G^[i] s) : x ! ≤ G^[i + 1] s :=
  (Nat.factorial_le_pow x).trans (powLeMax_4 hG s hx hx)

private theorem powBoundInProof_457 {i : ℕ} (hi : 1 ≤ i) : 2 ≤ G^[i] s := by
  refine xLePow_4 hG s (i := 1) ?_ hi
  rw [Function.iterate_one]
  exact (Nat.le_add_left 2 s).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 s))

end CoeffCondition

section MatrixDetCarrier

private theorem algebraMapEqTop_3 {B B' J C : Type} [CommRing B] [CommRing B'] [Algebra ℚ B'] [Algebra B B']
    [Finite C] (v : J → C → B) {r N₀ : ℕ} (hN₀ : 0 < N₀)
    (h : ∀ (A : Type) [Field A] (x : B →+* A), (N₀ : A) ≠ 0 →
      ∃ β : Fin r → J, LinearIndependent A fun b j => x (v (β b) j)) :
    Ideal.span (Set.range fun p : (Fin r → J) × (Fin r → C) =>
      algebraMap B B' (Matrix.of fun a b => v (p.1 b) (p.2 a)).det) = ⊤ := by
  classical
  by_contra hNeInProof
  obtain ⟨𝔪, hIdealDivisibility, hle⟩ := Ideal.exists_le_maximal _ hNeInProof
  let x : B →+* 𝔪.ResidueField := (algebraMap B' 𝔪.ResidueField).comp (algebraMap B B')
  have hN : (N₀ : 𝔪.ResidueField) ≠ 0 := by
    rw [← map_natCast ((algebraMap B' 𝔪.ResidueField).comp (algebraMap ℚ B')) N₀]
    exact (map_ne_zero _).mpr (by exact_mod_cast hN₀.ne')
  obtain ⟨β, hβ⟩ := h _ x hN
  obtain ⟨γ, hγ⟩ := matrixNeSubmodule (fun b j => x (v (β b) j)) hβ
  apply hγ
  have hmem : algebraMap B B' (Matrix.of fun a b => v (β b) (γ a)).det ∈ 𝔪 :=
    hle (Ideal.subset_span ⟨(β, γ), rfl⟩)
  have h0 := (Ideal.algebraMap_residueField_eq_zero (I := 𝔪)).mpr hmem
  rw [← RingHom.comp_apply, RingHom.map_det] at h0
  exact h0

private theorem linearIndependentGt_28 {B A J C : Type} [CommRing B] [Field A] (x : B →+* A)
    (v : J → C → B) {r : ℕ} (β : Fin r → J) (γ : Fin r → C)
    (h : x (Matrix.of fun a b => v (β b) (γ a)).det ≠ 0) :
    LinearIndependent A fun b j => x (v (β b) j) := by
  rw [RingHom.map_det] at h
  have hcols := Matrix.linearIndependent_cols_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))
  refine LinearIndependent.of_comp (LinearMap.funLeft A A γ) ?_
  have e : (LinearMap.funLeft A A γ) ∘ (fun b j => x (v (β b) j)) =
      fun b => Matrix.transpose (x.mapMatrix (Matrix.of fun a b => v (β b) (γ a))) b := by
    funext b a
    rfl
  rw [e]
  exact hcols

end MatrixDetCarrier

section Hull

variable {R K Λ : Type} [CommRing R] [Field K] [CharZero K] [Algebra R K] (w : Λ → R) (h : R)

private abbrev elimAlgebraMap_7 : Option Λ → K := fun o => o.elim (algebraMap R K h)⁻¹ fun l => algebraMap R K (w l)

private theorem algebraMapMembership_30 (hw : Function.Surjective (aeval w : MvPolynomial Λ ℤ →ₐ[ℤ] R))
    (a : R) :
    algebraMap R K a ∈ subalgebraInProof_16 (elimAlgebraMap_7 (K := K) w h) := by
  obtain ⟨P, rfl⟩ := hw a
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p l hp =>
    simpa using mul_mem hp (Algebra.subset_adjoin (Set.mem_range_self (f := elimAlgebraMap_7 (K := K) w h) (some l)))

private theorem algebraMapMembership_33 {N : ℕ} {d : R} (hd : algebraMap R K d = N * algebraMap R K h) :
    (algebraMap R K d)⁻¹ ∈ subalgebraInProof_16 (elimAlgebraMap_7 (K := K) w h) := by
  rw [hd, mul_inv, ← map_natCast (algebraMap ℚ K), ← map_inv₀]
  exact mul_mem (Subalgebra.algebraMap_mem _ _)
    (Algebra.subset_adjoin (Set.mem_range_self (f := elimAlgebraMap_7 (K := K) w h) none))

private theorem adjoinInductionMemMem_2 (hw : Function.Surjective (aeval w : MvPolynomial Λ ℤ →ₐ[ℤ] R))
    {N : ℕ} {d : R} (hd : algebraMap R K d = N * algebraMap R K h) (z : subalgebraInProof_31 (localizationAwayMap K d) K) :
    (z : K) ∈ subalgebraInProof_16 (elimAlgebraMap_7 (K := K) w h) := by
  have hB : ∀ b : localizationAwayMap K d, (b : K) ∈ subalgebraInProof_16 (elimAlgebraMap_7 (K := K) w h) := by
    rintro ⟨b, hb⟩
    change b ∈ _
    induction hb using Algebra.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff.mp hx]
      exact algebraMapMembership_33 w h hd
    | algebraMap a => exact algebraMapMembership_30 w h hw a
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  obtain ⟨z, hz⟩ := z
  change z ∈ _
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨m, rfl⟩ := hx
    change ((m : K))⁻¹ ∈ _
    rw [← map_natCast (algebraMap ℚ K), ← map_inv₀]
    exact Subalgebra.algebraMap_mem _ _
  | algebraMap b => exact hB b
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

end Hull

theorem ringHomKer_6 {R K Λ ι κ : Type} [CommRing R] [Field K] [CharZero K] [Algebra R K] [Fintype Λ] [Fintype ι] [Fintype κ]
    (hinj : Function.Injective (algebraMap R K)) (w : Λ → R)
    (hw : Function.Surjective (aeval w : MvPolynomial Λ ℤ →ₐ[ℤ] R)) (y : ι → K) (hy : ∀ a, y a ≠ 0)
    {G : ℕ → ℕ} (hG : ValuationCondition G) (hA : ArithmeticAbelianHeightsCondition_8 G) {s : ℕ}
    (heightLeFinrank : AlgebraicIndependentFamCondition s (Sum.elim (fun l => algebraMap R K (w l)) y)) (hκ : Fintype.card κ ≤ s)
    (H : κ → MvPolynomial Λ ℤ) (hH : ∀ i, Bounded s (H i)) (hH0 : ∀ i, aeval w (H i) ≠ 0)
    {N : ℕ} (inlInr : 0 < N) (hN : (G^[10] s)! ∣ N) (D : κ → R) (hD : ∀ i, D i = (N : R) * aeval w (H i))
    (hN' : N ∣ (G^[25] s)!) (i : κ) {ν : Type} [Fintype ν] (hgs : g ≤ s) (hν : Fintype.card ν ≤ s)
    (P : DerivDerivationVolumeMinorData (localizationAwayMap K (D i)) ν g y)
    (P' : DerivDerivationVolumeMinorData (subalgebraInProof_31 (localizationAwayMap K (D i)) K) ν g y) (hd : ∀ j f, P'.deriv j f = P.deriv j f)
    (hc : P'.carrierInProof_2 = P.carrierInProof_2) (hvImpl : P'.volume = P.volume) (c₀ : ι) (hf : P'.ChartDerivCondition c₀)
    [LinearOrder ι] (hsmImpl_2 : SmoothChartCondition_2 (subalgebraInProof_31 (localizationAwayMap K (D i)) K) y)
    (hg' : MvPolynomialAevalCondition_11 (subalgebraInProof_31 (localizationAwayMap K (D i)) K) y)
    (hsecImpl : ∀ 𝔪 : Ideal (subalgebraInProof_31 (localizationAwayMap K (D i)) K), 𝔪.IsMaximal →
      ∃ s' : Algebra.adjoin (subalgebraInProof_31 (localizationAwayMap K (D i)) K) (Set.range y) →ₐ[subalgebraInProof_31 (localizationAwayMap K (D i)) K]
        subalgebraInProof_31 (localizationAwayMap K (D i)) K, s' ⟨y c₀, Algebra.subset_adjoin ⟨c₀, rfl⟩⟩ ∉ 𝔪)
    (hvan : ∀ (B' : Type) [CommRing B'] [Algebra (localizationAwayMap K (D i)) B'] (q m : ℕ), G^[20] s ≤ m →
      UniformCechExactness.CardFilterCardCondition (UniformCechExactness.endMvPolynomial (RingHom.ker (aeval (R := localizationAwayMap K (D i)) y)) (Unit →₀ B'))
      (UniformCechExactness.submoduleMvPolynomial_3 (RingHom.ker (aeval (R := localizationAwayMap K (D i)) y)) (Unit →₀ B')) q m)
    (hp : Module.Projective (localizationAwayMap K (D i)) (iteratedPreimage (localizationAwayMap K (D i)) y (G^[20] s))) {r L : ℕ}
    (hr : Module.finrank (localizationAwayMap K (D i)) (iteratedPreimage (localizationAwayMap K (D i)) y (G^[20] s)) = r + 1)
    (l : Fin L → iteratedPreimage (localizationAwayMap K (D i)) y ((G^[20] s) + 2) →ₗ[localizationAwayMap K (D i)] localizationAwayMap K (D i))
    (V : Fin L → (Fin ((G^[20] s) + 2) → ι) → MvPolynomial Λ ℤ) (hBaseChangeIdentity_2 : L ≤ G^[40] s)
    (hVs : ∀ j γ, Bounded (G^[40] s) (V j γ))
    (hDepEqAlgebraMap : ∀ j γ, l j ⟨depInProof_12 y γ, depMemIteratedPreimage _ _ _⟩ = algebraMap R (localizationAwayMap K (D i)) (aeval w (V j γ)))
    (hsplit : ∃ t : Fin L → iteratedPreimage (localizationAwayMap K (D i)) y ((G^[20] s) + 2), ∀ u, u = ∑ j, l j u • t j)
    (hfieldImpl : ∀ (E : Fin g → ν) (j : Fin g) (β : Fin (G^[20] s) → ι), ∃ (C : (Fin ((G^[20] s) + 2) → ι) → MvPolynomial Λ ℤ)
      (e m' : ℕ), (∀ γ, Bounded (G^[30] s) (C γ)) ∧ e ≤ G^[30] s ∧ 0 < m' ∧ m' ∣ (G^[10] s)! ∧
      algebraMap R K ((m' : R) * aeval w (H i)) ^ e *
        (y c₀ ^ ((G^[20] s) + 2) * P.field E j (depInProof_12 y β / y c₀ ^ (G^[20] s))) =
        ∑ γ, algebraMap R K (aeval w (C γ)) * depInProof_12 y γ) :
    ∃ supportLeLog : ℕ, 0 < supportLeLog ∧ supportLeLog ∣ (G^[60] s)! ∧ ∀ (A : Type) [Field A] (x : localizationAwayMap K (D i) →+* A), (supportLeLog : A) ≠ 0 →
      ∃ β : Fin r → Fin (G^[20] s) → ι, LinearIndependent A fun b (j : (Fin g → ν) × Fin g × Fin L) => x (l j.2.2
        ⟨_, P.fieldMemIteratedPreimage hy j.1 j.2.1 c₀ (depMemIteratedPreimage _ y (β b))⟩) := by
  classical
  obtain ⟨τ, _, yb, hind, hτ, hcard, hsize⟩ := heightLeFinrank
  rw [Fintype.card_sum] at hcard
  have hIsDomainIdentity : IsDomain R := hinj.isDomain _
  have hHK : algebraMap R K (aeval w (H i)) ≠ 0 := fun h0 => hH0 i (hinj (by rw [h0, map_zero]))
  have extInProof_15 : (N : K) ≠ 0 := by exact_mod_cast inlInr.ne'
  have algebraMapInProof_152 : algebraMap R K (D i) = N * algebraMap R K (aeval w (H i)) := by rw [hD, map_mul, map_natCast]
  have hD0 : D i ≠ 0 := fun h0 => mul_ne_zero extInProof_15 hHK (by rw [← algebraMapInProof_152, h0, map_zero])
  have : IsNoetherianRing R := isNoetherianRing_of_surjective _ _ (aeval w).toRingHom hw
  have : IsLocalization.Away (D i) (localizationAwayMap K (D i)) := isLocalizationAway hinj hD0
  have : IsNoetherianRing (localizationAwayMap K (D i)) :=
    IsLocalization.isNoetherianRing (Submonoid.powers (D i)) _ inferInstance
  obtain ⟨N₀, hN₀, hNeDistinct_9⟩ := ringHomKer_13 hy P P' hd hc hvImpl c₀ hf hsmImpl_2 hg' hsecImpl (n₀ := G^[20] s)
    (fun B' _ _ q m hm => ringHomKer_14 y (fun B'' _ _ => hvan B'' q m hm) B') le_rfl hp hr l hsplit
  set val : (Fin (G^[20] s) → ι) → (Fin g → ν) × Fin g × Fin L → localizationAwayMap K (D i) := fun β j => l j.2.2
    ⟨_, P.fieldMemIteratedPreimage hy j.1 j.2.1 c₀ (depMemIteratedPreimage _ y β)⟩ with hvalImpl
  have htop := algebraMapEqTop_3 (B' := subalgebraInProof_31 (localizationAwayMap K (D i)) K) val hN₀ hNeDistinct_9
  obtain ⟨c, hc1⟩ := Ideal.mem_span_range_iff_exists_fun.mp (htop ▸ Submodule.mem_top :
    (1 : subalgebraInProof_31 (localizationAwayMap K (D i)) K) ∈ _)
  choose subringMvPolynomial_2 e m' hC he hPderivIdentity hm' heq using hfieldImpl
  have hentry : ∀ β (j : (Fin g → ν) × Fin g × Fin L),
      algebraMap R (localizationAwayMap K (D i)) ((m' j.1 j.2.1 β : R) * aeval w (H i)) ^ e j.1 j.2.1 β * val β j =
        ∑ γ, algebraMap R (localizationAwayMap K (D i)) (aeval w (subringMvPolynomial_2 j.1 j.2.1 β γ)) *
          algebraMap R (localizationAwayMap K (D i)) (aeval w (V j.2.2 γ)) := by
    intro β j
    have hpc : algebraMap R (localizationAwayMap K (D i)) ((m' j.1 j.2.1 β : R) * aeval w (H i)) ^ e j.1 j.2.1 β •
        (⟨_, P.fieldMemIteratedPreimage hy j.1 j.2.1 c₀ (depMemIteratedPreimage _ y β)⟩ :
          iteratedPreimage (localizationAwayMap K (D i)) y (G^[20] s + 2)) =
        ∑ γ, algebraMap R (localizationAwayMap K (D i)) (aeval w (subringMvPolynomial_2 j.1 j.2.1 β γ)) •
          (⟨depInProof_12 y γ, depMemIteratedPreimage _ _ _⟩ : iteratedPreimage (localizationAwayMap K (D i)) y (G^[20] s + 2)) := by
      apply Subtype.ext
      rw [Submodule.coe_smul, Submodule.coe_sum]
      simp only [Submodule.coe_smul, Algebra.smul_def, map_pow]
      exact heq j.1 j.2.1 β
    have := congrArg (l j.2.2) hpc
    simp only [map_smul, map_sum, hDepEqAlgebraMap, smul_eq_mul] at this
    exact this
  let DifferentiableAtMatrixCondition : MvPolynomial Λ ℤ := MvPolynomial.C (((G^[10] s)! : ℕ) : ℤ) * H i
  let Q : (Fin (G^[20] s) → ι) → (Fin g → ν) × Fin g × Fin L → MvPolynomial Λ ℤ := fun β j =>
    DifferentiableAtMatrixCondition ^ (G^[30] s - e j.1 j.2.1 β) * MvPolynomial.C ((((G^[10] s)! / m' j.1 j.2.1 β : ℕ) : ℤ) ^ e j.1 j.2.1 β) *
      ∑ γ, subringMvPolynomial_2 j.1 j.2.1 β γ * V j.2.2 γ
  have hQ : ∀ β j, algebraMap R (localizationAwayMap K (D i)) (aeval w DifferentiableAtMatrixCondition) ^ G^[30] s * val β j =
      algebraMap R (localizationAwayMap K (D i)) (aeval w (Q β j)) := by
    intro β j
    obtain ⟨q, hq⟩ := hm' j.1 j.2.1 β
    obtain ⟨k, hk⟩ : ∃ k, G^[30] s = k + e j.1 j.2.1 β := ⟨_, (Nat.sub_add_cancel (he _ _ _)).symm⟩
    have hdivImpl : (G^[10] s)! / m' j.1 j.2.1 β = q := by rw [hq, Nat.mul_div_cancel_left _ (hPderivIdentity _ _ _)]
    have h1 := hentry β j
    simp only [Q, DifferentiableAtMatrixCondition]
    rw [hdivImpl, hk, Nat.add_sub_cancel, hq]
    simp only [map_mul, map_pow, map_sum, Nat.cast_mul, map_natCast] at h1 ⊢
    linear_combination ((((m' j.1 j.2.1 β : ℕ) : localizationAwayMap K (D i)) * (q : localizationAwayMap K (D i)) *
      algebraMap R (localizationAwayMap K (D i)) (aeval w (H i))) ^ k * (q : localizationAwayMap K (D i)) ^ e j.1 j.2.1 β) * h1
  let finiteIndexInProof_44 := (Fin r → Fin (G^[20] s) → ι) × (Fin r → (Fin g → ν) × Fin g × Fin L)
  let minor : finiteIndexInProof_44 → localizationAwayMap K (D i) := fun p => (Matrix.of fun a b => val (p.1 b) (p.2 a)).det
  let mvPolynomialMatrix_15 : finiteIndexInProof_44 → MvPolynomial Λ ℤ := fun p => (Matrix.of fun a b => Q (p.1 b) (p.2 a)).det
  have hMatrixGt : ∀ p, algebraMap R (localizationAwayMap K (D i)) (aeval w DifferentiableAtMatrixCondition) ^ (G^[30] s * r) * minor p =
      algebraMap R (localizationAwayMap K (D i)) (aeval w (mvPolynomialMatrix_15 p)) := by
    intro p
    have e1 : ((algebraMap R (localizationAwayMap K (D i))).comp (aeval w).toRingHom).mapMatrix
        (Matrix.of fun a b => Q (p.1 b) (p.2 a)) =
        (algebraMap R (localizationAwayMap K (D i)) (aeval w DifferentiableAtMatrixCondition) ^ G^[30] s) • Matrix.of fun a b => val (p.1 b) (p.2 a) := by
      refine Matrix.ext fun a b => ?_
      exact (hQ (p.1 b) (p.2 a)).symm
    have e2 := congrArg Matrix.det e1
    rw [← RingHom.map_det, Matrix.det_smul, Fintype.card_fin, ← pow_mul] at e2
    exact e2.symm
  have hΛ : Fintype.card Λ ≤ s := by omega
  have hι : Fintype.card ι ≤ s := by omega
  have hAlgOfSizeEqHsize : ∀ l', AlgOfSize s yb (algebraMap R K (w l')) := fun l' => hsize (Sum.inl l')
  have logHeightLeNum := hA.1.1.2.1
  have hMinor := hA.2.2.2.1
  have hrle : r + 1 ≤ Fintype.card ι ^ G^[20] s := by
    have hpc : iteratedPreimage (localizationAwayMap K (D i)) y (G^[20] s) =
        Submodule.span (localizationAwayMap K (D i)) (Set.range fun β : Fin (G^[20] s) → ι => depInProof_12 y β) :=
      le_antisymm (iteratedPreimageSubmodule y _)
        (Submodule.span_le.mpr (by rintro _ ⟨β, rfl⟩; exact depMemIteratedPreimage _ y β))
    rw [← hr, hpc]
    exact (finrank_range_le_card (R := localizationAwayMap K (D i)) fun β : Fin (G^[20] s) → ι => depInProof_12 y β).trans_eq
      (by rw [Fintype.card_fun, Fintype.card_fin])
  set matrixGeneralLinearGroup_3 := G^[30] s * ((G^[10] s)! + s) + (G^[10] s)! ^ G^[30] s +
    (G^[30] s + G^[40] s + Fintype.card (Fin (G^[20] s + 2) → ι)) with hgQImpl
  have hBoundedDegreeIdentity_27 : Bounded ((G^[10] s)! + s) DifferentiableAtMatrixCondition :=
    boundedDegree_25 (boundedDegreeMvPolynomial_55 _ Nat.lt_two_pow_self.le) (hH i)
  have hQb : ∀ β j, Bounded matrixGeneralLinearGroup_3 (Q β j) := by
    intro β j
    have h1 := boundedDegree (Nat.mul_le_mul_right _ (Nat.sub_le (G^[30] s) (e j.1 j.2.1 β)))
      (boundedDegree_28 hBoundedDegreeIdentity_27 (G^[30] s - e j.1 j.2.1 β))
    have h2 : Bounded ((G^[10] s)! ^ G^[30] s)
        (MvPolynomial.C ((((G^[10] s)! / m' j.1 j.2.1 β : ℕ) : ℤ) ^ e j.1 j.2.1 β) : MvPolynomial Λ ℤ) := by
      have hle : ((G^[10] s)! / m' j.1 j.2.1 β) ^ e j.1 j.2.1 β ≤ 2 ^ ((G^[10] s)! ^ G^[30] s) :=
        ((Nat.pow_le_pow_left (Nat.div_le_self _ _) _).trans
          (Nat.pow_le_pow_right (Nat.factorial_pos _) (he _ _ _))).trans Nat.lt_two_pow_self.le
      have := boundedDegreeMvPolynomial_55 (σ := Λ) _ hle
      rwa [Nat.cast_pow] at this
    have h3 := boundedDegreeMembership_7 Finset.univ (fun γ => subringMvPolynomial_2 j.1 j.2.1 β γ * V j.2.2 γ)
      (fun γ _ => boundedDegree_25 (hC j.1 j.2.1 β γ) (hVs j.2.2 γ))
    rw [Finset.card_univ] at h3
    exact boundedDegree_25 (boundedDegree_25 h1 h2) h3
  set inrLeValuation := r * (matrixGeneralLinearGroup_3 + r) + s with hgvImpl
  have hBoundedDegreeIdentity_21 : ∀ p, Bounded inrLeValuation (mvPolynomialMatrix_15 p) := fun p => by
    have := boundedDegreeCard_23 (Matrix.of fun a b => Q (p.1 b) (p.2 a)) fun a b => hQb _ _
    rw [Fintype.card_fin] at this
    exact boundedDegree (Nat.le_add_right _ _) this
  let E : FieldCharZeroCharZeroQuotData := FieldCharZeroCharZeroQuotData.mk K τ yb hind
  have hLeAddLeftIdentity_6 : s ≤ inrLeValuation := Nat.le_add_left _ _
  have hAlgOfSizeIdentity_4 : ∀ p, AlgOfSize (G inrLeValuation) yb (aeval (fun l' => algebraMap R K (w l')) (mvPolynomialMatrix_15 p)) := fun p =>
    (logHeightLeNum E inrLeValuation Λ).1 (fun l' => algebraMap R K (w l')) _ (fun l' => algOfSize (hAlgOfSizeEqHsize l') hLeAddLeftIdentity_6)
      ⟨mvPolynomialMatrix_15 p, 1, hBoundedDegreeIdentity_21 p, boundedDegreeMvPolynomial_2 inrLeValuation, by simp, by simp⟩
  have hAevalEqAlgebraMap_4 : aeval (fun l' => algebraMap R K (w l')) (H i) = algebraMap R K (aeval w (H i)) :=
    (mvPolynomialIdentity_7 _ _ _).symm
  have hAlgOfSizeIdentity_8 : AlgOfSize (G s) yb (algebraMap R K (aeval w (H i)))⁻¹ :=
    (logHeightLeNum E s Λ).1 (fun l' => algebraMap R K (w l')) _ hAlgOfSizeEqHsize
      ⟨1, H i, boundedDegreeMvPolynomial_2 s, hH i, by rw [hAevalEqAlgebraMap_4]; exact hHK, by rw [hAevalEqAlgebraMap_4, mul_inv_cancel₀ hHK, map_one]⟩
  have hAlgOfSizeIdentity_50 : AlgOfSize (G s) yb (1 : K) :=
    (logHeightLeNum E s Λ).1 (fun l' => algebraMap R K (w l')) _ hAlgOfSizeEqHsize
      ⟨1, 1, boundedDegreeMvPolynomial_2 s, boundedDegreeMvPolynomial_2 s, by simp, by simp⟩
  set g' := G inrLeValuation + G s + Fintype.card finiteIndexInProof_44 + s + 1 with hg'
  have hMvPolynomialEqZero : s ≤ G s := (Nat.le_add_right s 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 s))
  have hAlgebraMapIdentity_286 : algebraMap R K (aeval w DifferentiableAtMatrixCondition) = ((G^[10] s)! : ℕ) * algebraMap R K (aeval w (H i)) := by
    simp [DifferentiableAtMatrixCondition]
  have hAlgebraMapDistinct_34 : algebraMap R K (aeval w DifferentiableAtMatrixCondition) ≠ 0 := by
    rw [hAlgebraMapIdentity_286]
    exact mul_ne_zero (by exact_mod_cast (Nat.factorial_pos _).ne') hHK
  have hValueEqZero_23 : ∀ p, aeval (fun l' => algebraMap R K (w l')) (mvPolynomialMatrix_15 p) =
      algebraMap R K (aeval w DifferentiableAtMatrixCondition) ^ (G^[30] s * r) * (minor p : K) := by
    intro p
    rw [← mvPolynomialIdentity_7, show algebraMap R K (aeval w (mvPolynomialMatrix_15 p)) =
      ((algebraMap R (localizationAwayMap K (D i)) (aeval w (mvPolynomialMatrix_15 p)) : localizationAwayMap K (D i)) : K) from rfl, ← hMatrixGt p]
    rfl
  have hcKImpl : ∑ p, (c p : K) * (minor p : K) = 1 := by
    have := congrArg (fun z : subalgebraInProof_31 (localizationAwayMap K (D i)) K => (z : K)) hc1
    simpa using this
  obtain ⟨supportLeLog, a, hLeadingCoeffNeMulNeZero, hLeOfDvdIdentity_4, -, hMinor_2⟩ := hMinor E g' (Option Λ) finiteIndexInProof_44 Unit
    (elimAlgebraMap_7 (K := K) w (aeval w (H i))) (fun q => aeval (fun l' => algebraMap R K (w l')) (mvPolynomialMatrix_15 q.1))
    (fun _ => (1 : K))
    ⟨hτ.trans (by omega), by simp [Fintype.card_option]; omega, fun o => by
      cases o with
      | none => exact algOfSize hAlgOfSizeIdentity_8 (by omega)
      | some l' => exact algOfSize (hAlgOfSizeEqHsize l') (by omega)⟩
    ⟨hτ.trans (by omega), by simp; omega, fun q => algOfSize (hAlgOfSizeIdentity_4 q.1) (by omega)⟩
    ⟨hτ.trans (by omega), by simp; omega, fun _ => algOfSize hAlgOfSizeIdentity_50 (by omega)⟩ (by omega)
    ⟨fun p => ⟨(c p : K) * (algebraMap R K (aeval w DifferentiableAtMatrixCondition) ^ (G^[30] s * r))⁻¹,
      mul_mem (adjoinInductionMemMem_2 w _ hw algebraMapInProof_152 (c p))
        (by rw [← inv_pow]; exact pow_mem (algebraMapMembership_33 w _ hAlgebraMapIdentity_286) _)⟩, fun _ => by
      simp only [hValueEqZero_23]
      rw [← hcKImpl]
      refine Finset.sum_congr rfl fun p _ => ?_
      field_simp⟩
  have hlev : g' ≤ G^[51] s := by
    have L' := fun {i j x : ℕ} (hx : x ≤ G^[i] s) (hij : i ≤ j) => xLePow_4 hG s hx hij
    have hs0 : s ≤ G^[0] s := le_rfl
    have hM0Impl : (G^[10] s)! ≤ G^[11] s := powBoundInProof_1938 hG s le_rfl
    have hDiscrEqOne : (G^[10] s)! + s ≤ G^[12] s := addLeMax hG s hM0Impl (L' hs0 (by norm_num))
    have hA1 : G^[30] s * ((G^[10] s)! + s) + (G^[10] s)! ^ G^[30] s ≤ G^[32] s :=
      addLeMax hG s (mulLeMax_2 hG s le_rfl (L' hDiscrEqOne (by norm_num)))
        (powLeMax_4 hG s (L' hM0Impl (by norm_num)) le_rfl)
    have hn2 : G^[20] s + 2 ≤ G^[21] s := addLeMax hG s le_rfl (powBoundInProof_457 hG s (by norm_num))
    have hγ : Fintype.card (Fin (G^[20] s + 2) → ι) ≤ G^[22] s := by
      rw [Fintype.card_fun, Fintype.card_fin]
      exact powLeMax_4 hG s (L' (hι.trans hs0) (by norm_num)) hn2
    have hPowIdentity_233 : matrixGeneralLinearGroup_3 ≤ G^[43] s :=
      addLeMax hG s (L' hA1 (by norm_num))
        (addLeMax hG s (addLeMax hG s (L' le_rfl (by norm_num)) le_rfl) (L' hγ (by norm_num)))
    have hβ : Fintype.card ι ^ G^[20] s ≤ G^[21] s := powLeMax_4 hG s (L' (hι.trans hs0) (by norm_num)) le_rfl
    have hr' : r ≤ G^[21] s := by omega
    have hPowIdentity_65 : inrLeValuation ≤ G^[46] s :=
      addLeMax hG s (mulLeMax_2 hG s (L' hr' (by norm_num))
        (addLeMax hG s hPowIdentity_233 (L' hr' (by norm_num)))) (L' hs0 (by norm_num))
    have hPowEqBy_625 : G inrLeValuation ≤ G^[47] s := by
      rw [Function.iterate_succ_apply']
      exact hG.1 hPowIdentity_65
    have hPowEqIterateOne : G s ≤ G^[47] s := L' (by rw [Function.iterate_one]) (by norm_num)
    have hMI : Fintype.card finiteIndexInProof_44 ≤ G^[44] s := by
      simp only [finiteIndexInProof_44, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
      have hAddIdentity_25 : Fintype.card ν ^ g ≤ G^[1] s := powLeMax_4 hG s (hν.trans hs0) (hgs.trans hs0)
      have hGLeSize : g * L ≤ G^[41] s := mulLeMax_2 hG s (L' (hgs.trans hs0) (by norm_num)) hBaseChangeIdentity_2
      have hcol : Fintype.card ν ^ g * (g * L) ≤ G^[42] s := mulLeMax_2 hG s (L' hAddIdentity_25 (by norm_num)) hGLeSize
      exact mulLeMax_2 hG s (powLeMax_4 hG s (L' hβ (by norm_num)) (L' hr' (by norm_num)))
        (powLeMax_4 hG s hcol (L' hr' (by norm_num)))
    exact addLeMax hG s (addLeMax hG s (addLeMax hG s (addLeMax hG s hPowEqBy_625 hPowEqIterateOne)
      (L' hMI (by norm_num))) (L' hs0 (by norm_num)))
      (L' (i := 1) (one_le_two.trans (powBoundInProof_457 hG s le_rfl)) (by norm_num))
  refine ⟨supportLeLog, hLeadingCoeffNeMulNeZero, Nat.dvd_factorial hLeadingCoeffNeMulNeZero (hLeOfDvdIdentity_4.trans ?_), fun A _ x hx => ?_⟩
  · calc G g' ≤ G (G^[51] s) := hG.1 hlev
      _ = G^[52] s := (Function.iterate_succ_apply' G 51 s).symm
      _ ≤ G^[60] s := powBoundInProof_6 hG s (by norm_num)
  by_contra hallImpl
  have hzeroImpl : ∀ p : finiteIndexInProof_44, x (minor p) = 0 := fun p => by
    by_contra hp
    exact hallImpl ⟨p.1, linearIndependentGt_28 x val p.1 p.2 hp⟩
  let hSubsetAdjoinIdentity_5 : localizationAwayMap K (D i) := (N : localizationAwayMap K (D i)) *
    ⟨(algebraMap R K (D i))⁻¹, Algebra.subset_adjoin (Set.mem_singleton _)⟩
  let hToOverEqSpecIdentity_2 : Option Λ → localizationAwayMap K (D i) := fun o => o.elim hSubsetAdjoinIdentity_5 fun l' => algebraMap R (localizationAwayMap K (D i)) (w l')
  have hwB : (fun o => algebraMap (localizationAwayMap K (D i)) K (hToOverEqSpecIdentity_2 o)) = elimAlgebraMap_7 (K := K) w (aeval w (H i)) := by
    funext o
    cases o with
    | none =>
      change (N : K) * (algebraMap R K (D i))⁻¹ = (algebraMap R K (aeval w (H i)))⁻¹
      rw [algebraMapInProof_152]
      field_simp
    | some l' => rfl
  have hAevalIdentity_126 : (supportLeLog : localizationAwayMap K (D i)) = ∑ p : finiteIndexInProof_44, aeval hToOverEqSpecIdentity_2 (a p) *
      (algebraMap R (localizationAwayMap K (D i)) (aeval w DifferentiableAtMatrixCondition) ^ (G^[30] s * r) * minor p) := by
    apply FaithfulSMul.algebraMap_injective (localizationAwayMap K (D i)) K
    have := hMinor_2 ()
    rw [mul_one] at this
    rw [map_natCast, map_sum, this]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_mul, mvPolynomialIdentity_7, hwB, hValueEqZero_23 p]
    rfl
  apply hx
  rw [← map_natCast x, hAevalIdentity_126, map_sum]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [map_mul, map_mul, hzeroImpl p, mul_zero, mul_zero]

end Arithmetic.AbelianHeights.SizedThetaPresentations
