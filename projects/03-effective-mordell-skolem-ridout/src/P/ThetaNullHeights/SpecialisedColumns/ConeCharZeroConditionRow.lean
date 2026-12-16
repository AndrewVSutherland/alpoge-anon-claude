module
public import P.ThetaNullHeights.SpecialisedColumns.LinearIndependentColCondition
public import P.ThetaNullHeights.SpecialisedColumns.KeyElim
public import P.ThetaNullHeights.SpecialisedColumns.ValuationMatrix
public import P.ThetaNullHeights.SpecialisedColumns.CompApplyAlgebraMap
public import P.ThetaNullHeights.SpecialisedColumns.HspanSubmodule

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.ThetaNullHeight.ConeCharZeroCondition

open MvPolynomial Arithmetic.V.EffectiveForm Matrix Finset

section Transfer

variable {ι K S : Type} [Field K] [CommRing S] {w : ι → K} {x : ι → S}

theorem aevalIdentity_903 (hx : Specialises w x) {G H : MvPolynomial ι ℤ} (h : aeval w G = aeval w H) :
    aeval x G = aeval x H := by
  have := hx (G - H) (by rw [map_sub, h, sub_self])
  rwa [map_sub, sub_eq_zero] at this

theorem aevalEqA_5 {a : K} (h : a ∈ Subring.closure (Set.range w)) :
    ∃ q : MvPolynomial ι ℤ, aeval w q = a := by
  have h' : a ∈ Algebra.adjoin ℤ (Set.range w) := by rw [Algebra.adjoin_int]; exact h
  rw [Algebra.adjoin_range_eq_range_aeval] at h'
  obtain ⟨q, hq⟩ := h'
  exact ⟨q, hq⟩

theorem aevalEqOne_8 {F : MvPolynomial ι ℤ} (h : SubringClosureCondition_3 w (aeval w F)) :
    ∃ q : MvPolynomial ι ℤ, ∀ {S : Type} [CommRing S] (x : ι → S), Specialises w x → aeval x F * aeval x q = 1 := by
  obtain ⟨q, hq⟩ := aevalEqA_5 h.2
  refine ⟨q, fun x hx => ?_⟩
  have := aevalIdentity_903 hx (G := F * q) (H := 1) (by rw [map_mul, hq, map_one, mul_inv_cancel₀ h.1])
  simpa using this

end Transfer

theorem aevalEqMatrix {ι R S n : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype n] [DecidableEq n]
    (x : ι → S) (M : n → n → MvPolynomial ι R) :
    aeval x (Matrix.of M).det = (Matrix.of fun i j => aeval x (M i j)).det := by
  rw [AlgHom.map_det]; rfl

theorem sumIdentity_847 {E S : Type} [Fintype E] [DecidableEq E] [CommRing S] {g : ℕ} (fr : Fin g → E) (a : Fin g → S)
    (F : E → S) : ∑ e, (∑ j, if fr j = e then a j else 0) * F e = ∑ j, a j * F (fr j) := by
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

theorem linearIndependentGtSum_2 {K L : Type} [Field K] {g r k : ℕ} (σ : Fin r ⊕ Fin k ≃ Fin g)
    (v : Fin g → L → K) (hvImpl : LinearIndependent K v) (M : Fin r → Fin g → K)
    (hM : ∀ i i', M i (σ (.inl i')) = if i = i' then 1 else 0) (c : K) (hc : c ≠ 0) :
    LinearIndependent K fun i l => c * ∑ j, M i j * v j l := by
  rw [Fintype.linearIndependent_iff] at hvImpl ⊢
  intro a ha i'
  have hsum : ∀ l, ∑ j, (c * ∑ i, a i * M i j) * v j l = ∑ i, a i * (c * ∑ j, M i j * v j l) := fun l => by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h1 : ∑ j, (c * ∑ i, a i * M i j) • v j = 0 := by
    funext l
    have := congr_fun ha l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
    rw [hsum l, this]
  have h2 := hvImpl _ h1 (σ (.inl i'))
  simp only [hM, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h2
  exact (mul_eq_zero.1 h2).resolve_left hc

section RedData

variable {𝒞 : Cone} {g r k : ℕ} {𝓗 : ConeFintypeDecEqLabelData 𝒞 g} {σ : Fin r ⊕ Fin k ≃ Fin g} {ι K τ : Type} [Field K]
  [DecidableEq τ] {w : ι → K} (Λ : ConePointFreePointData 𝓗 σ w τ) {S : Type} [CommRing S] {x : ι → S}

include Λ in
theorem aevalEqZero_130 (hx : Specialises w x) : ∀ G ∈ 𝒞.I, aeval (x ∘ Λ.point) G = 0 := fun G hG => by
  rw [← aeval_rename]
  exact hx _ (by rw [aeval_rename]; exact Λ.relations G hG)

theorem pointTangent (hx : Specialises w x) (t : τ) : ConeFintypeDecEqLabelData.EqnCondition 𝒞 (x ∘ Λ.point) (x ∘ Λ.tangent t) := by
  intro G hG
  have := aevalIdentity_903 hx (G := ∑ l, X (Λ.tangent t l) * rename Λ.point (pderiv l G)) (H := 0)
    (by simpa [aeval_rename] using Λ.isTangent t G hG)
  simpa [aeval_rename] using this

theorem conjIdentityEqZero_4 (hx : Specialises w x) {a : 𝒞.θ}
    (hkerImpl : ∀ i t e, ∑ j, w (Λ.ν i j) * 𝓗.conjIdentity (w ∘ Λ.point) a (w ∘ Λ.tangent t) (Λ.frame j) e = 0)
    (i : Fin r) (t : τ) (e : 𝓗.E) :
    ∑ j, x (Λ.ν i j) * 𝓗.conjIdentity (x ∘ Λ.point) a (x ∘ Λ.tangent t) (Λ.frame j) e = 0 := by
  have := aevalIdentity_903 hx (G := ∑ j, X (Λ.ν i j) * ∑ c, rename Λ.point (𝓗.R a (Λ.frame j) e c) * X (Λ.tangent t (.inl c)))
    (H := 0) (by simpa [aeval_rename, ConeFintypeDecEqLabelData.conjIdentity] using hkerImpl i t e)
  simpa [aeval_rename, ConeFintypeDecEqLabelData.conjIdentity] using this

theorem nIdentity_53 (hx : Specialises w x) {i : ι} {n : ℤ} (h : w i = n) : x i = n := by
  simpa using aevalIdentity_903 hx (G := X i) (H := C n) (by simpa using h)

theorem cEqWittVector (hx : Specialises w x) (i i' : Fin r) : x (Λ.ν i (σ (.inl i'))) = if i = i' then 1 else 0 := by
  have h := Λ.split i i'
  split_ifs at h ⊢
  · exact_mod_cast nIdentity_53 hx (n := 1) (by simpa using h)
  · exact_mod_cast nIdentity_53 hx (n := 0) (by simpa using h)

theorem targetEqAeval (hx : Specialises w x) (q : (Fin g → 𝓗.E) × 𝒞.Φ) :
    x (Λ.target q) = aeval (x ∘ Λ.point) (𝓗.D q.1 * 𝒞.W q.2 ^ r) := by
  rw [← aeval_rename]
  simpa using aevalIdentity_903 hx (G := X (Λ.target q)) (H := rename Λ.point (𝓗.D q.1 * 𝒞.W q.2 ^ r))
    (by simpa [aeval_rename] using Λ.target_eq q)

theorem aevalIdentity_713 (hx : Specialises w x) (I : Fin k → 𝓗.E) :
    aeval (x ∘ Λ.point) (𝓗.D Λ.frame) ^ k * x (Λ.u I) = aeval (x ∘ Λ.point) (𝓗.D Λ.frame) *
      (Matrix.of fun i j => Sum.elim (fun i => x ∘ Λ.ν i)
        (fun i => 𝓗.isOfFinOrderEqValuationIdentity (x ∘ Λ.point) Λ.frame (I i)) i (σ j)).det := by
  have key : ∀ {S : Type} [CommRing S] (y : ι → S), aeval y ((rename Λ.point (𝓗.D Λ.frame)) ^ k * X (Λ.u I)) =
      aeval (y ∘ Λ.point) (𝓗.D Λ.frame) ^ k * y (Λ.u I) ∧
      aeval y (rename Λ.point (𝓗.D Λ.frame) * (Matrix.of fun i j => Sum.elim (fun i j => X (Λ.ν i j))
        (fun i j => rename Λ.point (𝓗.D (Function.update Λ.frame j (I i)))) i (σ j)).det) =
      aeval (y ∘ Λ.point) (𝓗.D Λ.frame) * (Matrix.of fun i j => Sum.elim (fun i => y ∘ Λ.ν i)
        (fun i => 𝓗.isOfFinOrderEqValuationIdentity (y ∘ Λ.point) Λ.frame (I i)) i (σ j)).det := by
    intro S _ y
    refine ⟨by simp [aeval_rename], ?_⟩
    rw [map_mul, aevalEqMatrix, aeval_rename]
    congr 2
    ext i j
    rcases i with i | i <;> simp [aeval_rename, ConeFintypeDecEqLabelData.isOfFinOrderEqValuationIdentity]
  rw [← (key x).1, ← (key x).2]
  exact aevalIdentity_903 hx (by rw [(key w).1, (key w).2]; exact Λ.u_eq I)

end RedData

section PrimeSubfieldCondition

variable {𝒞 : Cone} {g r k : ℕ} {𝓗 : ConeFintypeDecEqLabelData 𝒞 g} {σ : Fin r ⊕ Fin k ≃ Fin g} {ι K τ : Type} [Field K]
  [DecidableEq τ] [Fintype τ] {w : ι → K} (Λ : ConePointFreePointData 𝓗 σ w τ) {p : ℕ} [Fact p.Prime]

theorem aevalIdentity_875 [CharZero K] (hL : 𝓗.ModelCondition) (hopen : 𝓗.AevalIsUnitCondition (w ∘ Λ.point)) {S : Type} [CommRing S] {x : ι → S}
    (hx : Specialises w x) (E : Fin g → 𝓗.E) :
    aeval (x ∘ Λ.point) (𝓗.D Λ.frame) ^ g * aeval (x ∘ Λ.point) (𝓗.D E) = aeval (x ∘ Λ.point) (𝓗.D Λ.frame) *
      (Matrix.of fun i j => 𝓗.isOfFinOrderEqValuationIdentity (x ∘ Λ.point) Λ.frame (E i) j).det := by
  have key : ∀ {S : Type} [CommRing S] (y : ι → S),
      aeval y (rename Λ.point (𝓗.D Λ.frame) ^ g * rename Λ.point (𝓗.D E)) =
        aeval (y ∘ Λ.point) (𝓗.D Λ.frame) ^ g * aeval (y ∘ Λ.point) (𝓗.D E) ∧
      aeval y (rename Λ.point (𝓗.D Λ.frame) *
        (Matrix.of fun i j => rename Λ.point (𝓗.D (Function.update Λ.frame j (E i)))).det) =
        aeval (y ∘ Λ.point) (𝓗.D Λ.frame) * (Matrix.of fun i j => 𝓗.isOfFinOrderEqValuationIdentity (y ∘ Λ.point) Λ.frame (E i) j).det := by
    intro S _ y
    refine ⟨by simp [aeval_rename], ?_⟩
    rw [map_mul, aevalEqMatrix, aeval_rename]
    simp [aeval_rename, ConeFintypeDecEqLabelData.isOfFinOrderEqValuationIdentity]
  rw [← (key x).1, ← (key x).2]
  exact aevalIdentity_903 hx (by rw [(key w).1, (key w).2]; exact (hL K _ hopen).1 Λ.frame E)

theorem pointGtRename {S : Type} [Field S] {x : ι → S} {δ : MvPolynomial ι ℤ → S}
    (hδ : AevalMvPolynomialCondition p (EffectiveAlgebra.evalEqZero_4 w) x δ) :
    AevalMvPolynomialCondition p 𝒞.I (x ∘ Λ.point) fun G => δ (rename Λ.point G) := by
  refine ⟨?_, fun G hG => hδ.2 _ ?_⟩
  · have h := hδ.1.comp (rename Λ.point : MvPolynomial _ ℤ →ₐ[ℤ] MvPolynomial ι ℤ).toRingHom
    have e : (aeval (x ∘ Λ.point) : MvPolynomial _ ℤ →ₐ[ℤ] S).toRingHom =
        (aeval x : MvPolynomial ι ℤ →ₐ[ℤ] S).toRingHom.comp (rename Λ.point).toRingHom :=
      RingHom.ext fun G => by simp [aeval_rename]
    rw [e]
    exact h
  · show aeval w (rename Λ.point G) = 0
    rw [aeval_rename]
    exact Λ.relations G hG

def row (P : 𝓗.LabelConstMvPolynomialData (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p)) (ξ : 𝒞.θ → MvPolynomial ι ℤ) (mvPolynomialInProof_1055 : MvPolynomial ι ℤ) (f₀ : 𝒞.Φ)
    (l : P.Label) (i : Fin r) : MvPolynomial ι (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) :=
  MvPolynomial.map (algebraMap ℤ _) mvPolynomialInProof_1055 ^ p * ∑ j, X (Λ.ν i j) ^ p * (rename Λ.point (P.const l f₀ (Λ.frame j)) +
    ∑ c, rename Λ.point (P.lin l f₀ (Λ.frame j) c) * MvPolynomial.map (algebraMap ℤ _) (ξ c))

theorem aevalIdentity_492 (P : 𝓗.LabelConstMvPolynomialData (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p)) (ξ : 𝒞.θ → MvPolynomial ι ℤ) (mvPolynomialInProof_1055 : MvPolynomial ι ℤ)
    (f₀ : 𝒞.Φ) (l : P.Label) (i : Fin r) {S : Type} [CommRing S] [Algebra (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) S] (x : ι → S) :
    aeval x (row Λ P ξ mvPolynomialInProof_1055 f₀ l i) = aeval x mvPolynomialInProof_1055 ^ p *
      ∑ j, x (Λ.ν i j) ^ p * P.valueImpl (x ∘ Λ.point) (fun c => aeval x (ξ c)) l f₀ (Λ.frame j) := by
  simp [row, ConeFintypeDecEqLabelData.LabelConstMvPolynomialData.valueImpl, aeval_rename, aeval_map_algebraMap]

theorem valueIdentity_45 (P : 𝓗.LabelConstMvPolynomialData (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p)) (ξ : 𝒞.θ → MvPolynomial ι ℤ) (f₀ : 𝒞.Φ) {a₀ : 𝒞.θ}
    (hkerImpl : ∀ i t e, ∑ j, w (Λ.ν i j) * 𝓗.conjIdentity (w ∘ Λ.point) a₀ (w ∘ Λ.tangent t) (Λ.frame j) e = 0)
    {S : Type} [Field S] [Algebra (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) S] {x : ι → S} {δ : MvPolynomial ι ℤ → S}
    (hx : Specialises w x) (hPowEqMatrix : P.EulerAevalLinLabelData p (x ∘ Λ.point))
    (hu : IsUnit (x (Λ.point (.inl a₀)) * aeval (x ∘ Λ.point) (𝒞.W f₀ * 𝓗.D Λ.frame)))
    (hξ : ∀ c, δ (X (Λ.point (.inl c))) =
      aeval x (ξ c) + ∑ t, δ (X (Λ.point (.inl (Λ.free t)))) * x (Λ.tangent t (.inl c)) ^ p)
    (l : P.Label) (i : Fin r) :
    ∑ j, x (Λ.ν i j) ^ p * P.valueImpl (x ∘ Λ.point) (fun c => aeval x (ξ c)) l f₀ (Λ.frame j) =
      ∑ j, x (Λ.ν i j) ^ p * P.valueImpl (x ∘ Λ.point) (fun c => δ (X (Λ.point (.inl c)))) l f₀ (Λ.frame j) := by
  haveI : CharP S p := charP_of_injective_algebraMap (algebraMap (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) S).injective p
  have hflatImpl : ∀ t, ∑ j, x (Λ.ν i j) ^ p *
      ∑ c, aeval (x ∘ Λ.point) (P.lin l f₀ (Λ.frame j) c) * x (Λ.tangent t (.inl c)) ^ p = 0 := by
    intro t
    have h := hPowEqMatrix.flat (x ∘ Λ.tangent t) (pointTangent Λ hx t) a₀ f₀ Λ.frame hu
      (fun e => ∑ j, if Λ.frame j = e then x (Λ.ν i j) else 0)
      (fun e' => by rw [sumIdentity_847]; exact conjIdentityEqZero_4 Λ hx hkerImpl i t e') l
    have hz : ∀ e, (∑ j, if Λ.frame j = e then x (Λ.ν i j) else 0) ^ p =
        ∑ j, if Λ.frame j = e then x (Λ.ν i j) ^ p else 0 := fun e => by
      rw [sum_pow_char]
      exact Finset.sum_congr rfl fun j _ => by
        split_ifs
        · rfl
        · exact zero_pow (Fact.out : p.Prime).ne_zero
    simp only [hz, mul_assoc, ← Finset.mul_sum] at h
    rw [sumIdentity_847] at h
    exact h
  have hzeroImpl : ∑ j, x (Λ.ν i j) ^ p * ∑ c, aeval (x ∘ Λ.point) (P.lin l f₀ (Λ.frame j) c) *
      ∑ t, δ (X (Λ.point (.inl (Λ.free t)))) * x (Λ.tangent t (.inl c)) ^ p = 0 := by
    have e : ∀ j, x (Λ.ν i j) ^ p * ∑ c, aeval (x ∘ Λ.point) (P.lin l f₀ (Λ.frame j) c) *
        ∑ t, δ (X (Λ.point (.inl (Λ.free t)))) * x (Λ.tangent t (.inl c)) ^ p =
        ∑ t, δ (X (Λ.point (.inl (Λ.free t)))) * (x (Λ.ν i j) ^ p *
          ∑ c, aeval (x ∘ Λ.point) (P.lin l f₀ (Λ.frame j) c) * x (Λ.tangent t (.inl c)) ^ p) := fun j => by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    simp only [e]
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, hflatImpl]
  rw [show (fun c => δ (X (Λ.point (.inl c)))) = fun c => aeval x (ξ c) +
      ∑ t, δ (X (Λ.point (.inl (Λ.free t)))) * x (Λ.tangent t (.inl c)) ^ p from funext hξ]
  simp only [ConeFintypeDecEqLabelData.LabelConstMvPolynomialData.valueImpl, mul_add, Finset.sum_add_distrib]
  rw [hzeroImpl, add_zero]

end PrimeSubfieldCondition

theorem valuationBound_121 (hB : ValuationSubringValuationCondition_9) {S : Type} [Field S] (O : ValuationSubring S) {r k g : ℕ}
    (σ : Fin r ⊕ Fin k ≃ Fin g) {FrameCondition matrixInProof_7 : Type} (p : ℕ) [Fact p.Prime] [CharP S p] (V Vf : FrameCondition → matrixInProof_7 → S)
    (fr E : Fin g → matrixInProof_7) (nu : Fin r → Fin g → S) (coord : matrixInProof_7 → Fin g → S) (U : (Fin k → matrixInProof_7) → S)
    (W₀ Wf matrixSubmodule_2 D₀ hPowIdentity_124 derivationInProof_136 T β : S) (col : Fin r → FrameCondition) (ratFuncSubmodule : Fin r → Fin r → S)
    (hW : W₀ * matrixSubmodule_2 = 1) (hD : D₀ * hPowIdentity_124 = 1) (hPowIdentity_9 : ∀ l e, Wf ^ p * V l e = W₀ ^ p * Vf l e)
    (hR : ∀ i i', ratFuncSubmodule i i' = matrixSubmodule_2 ^ p * ∑ j, nu i j ^ p * V (col i') (fr j))
    (hPowEqCoord : ∀ l e, D₀ ^ p * Vf l e = ∑ j, coord e j ^ p * Vf l (fr j))
    (hbdImpl : ∀ l e, O.valuation (Vf l e) ≤ O.valuation β)
    (hPowEqMatrix : D₀ ^ g * derivationInProof_136 = D₀ * (Matrix.of fun i j => coord (E i) j).det)
    (hu : ∀ I, D₀ ^ k * U I = D₀ * (Matrix.of fun i j => Sum.elim nu (fun i => coord (I i)) i (σ j)).det)
    (hT : T = derivationInProof_136 * Wf ^ r) :
    ∃ I : Fin k → matrixInProof_7, O.valuation ((Matrix.of ratFuncSubmodule).det * T ^ p) ≤ O.valuation (U I ^ p * β ^ r) := by
  have hWp : (W₀ * matrixSubmodule_2) ^ p = 1 := by rw [hW, one_pow]
  have hAdjoinMembership : (D₀ * hPowIdentity_124) ^ p = 1 := by rw [hD, one_pow]
  have hCastSuccIdentity : (D₀ * hPowIdentity_124) ^ g = 1 := by rw [hD, one_pow]
  have hValueEqZero_19 : (D₀ * hPowIdentity_124) ^ k = 1 := by rw [hD, one_pow]
  have hcrImpl : ∀ l e, matrixSubmodule_2 ^ p * Wf ^ p * V l e = Vf l e := fun l e => by
    linear_combination matrixSubmodule_2 ^ p * hPowIdentity_9 l e + Vf l e * hWp
  have frob : ∀ {n : Type} [Fintype n] [DecidableEq n] (M : n → n → S),
      (Matrix.of fun i j => M i j ^ p).det = (Matrix.of M).det ^ p := fun M => by
    calc (Matrix.of fun i j => M i j ^ p).det = ((frobenius S p).mapMatrix (Matrix.of M)).det := by
          congr 1
      _ = frobenius S p (Matrix.of M).det := (RingHom.map_det _ _).symm
      _ = _ := frobenius_def _ _
  let A : Fin r → Fin g → S := fun i j => Vf (col i) (fr j)
  let ν' : Fin r → Fin g → S := fun i j => nu i j ^ p
  let h : Fin g → Fin g → S := fun j' j => (hPowIdentity_124 * coord (E j') j) ^ p
  have coeffInProof_56 : ∀ i e, A i ⬝ᵥ h e = Vf (col i) (E e) := by
    intro i e
    simp only [A, h, dotProduct, mul_pow]
    have := hPowEqCoord (col i) (E e)
    calc ∑ j, Vf (col i) (fr j) * (hPowIdentity_124 ^ p * coord (E e) j ^ p) =
          hPowIdentity_124 ^ p * ∑ j, coord (E e) j ^ p * Vf (col i) (fr j) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = Vf (col i) (E e) := by rw [← this]; linear_combination Vf (col i) (E e) * hAdjoinMembership
  obtain ⟨E₂, monicInProof_35⟩ := hB S O r k g σ ν' A h β fun i e => by rw [coeffInProof_56]; exact hbdImpl _ _
  refine ⟨E ∘ E₂, ?_⟩
  have hMatrixEqPow_4 : (Matrix.of h).det = (hPowIdentity_124 * derivationInProof_136) ^ p := by
    rw [show Matrix.of h = Matrix.of fun j' j => (hPowIdentity_124 * coord (E j') j) ^ p from rfl, frob]
    congr 1
    have := det_mul_column (fun _ : Fin g => hPowIdentity_124) (Matrix.of fun i j => coord (E i) j)
    simp only [of_apply] at this
    rw [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    linear_combination (-hPowIdentity_124 ^ (g + 1)) * hPowEqMatrix - hPowIdentity_124 ^ g * (Matrix.of fun i j => coord (E i) j).det * hD +
      hPowIdentity_124 * derivationInProof_136 * hCastSuccIdentity
  have hZModEqDet : (Matrix.of fun i j => Sum.elim ν' (h ∘ E₂) i (σ j)).det = (hPowIdentity_124 * U (E ∘ E₂)) ^ p := by
    have e1 : (Matrix.of fun i j => Sum.elim ν' (h ∘ E₂) i (σ j)) = Matrix.of fun i j =>
        (Sum.elim (fun _ => (1 : S)) (fun _ => hPowIdentity_124) i *
          Sum.elim nu (fun i => coord ((E ∘ E₂) i)) i (σ j)) ^ p := by
      ext i j; rcases i with i | i <;> simp [ν', h]
    rw [e1, frob]
    congr 1
    have := det_mul_column (Sum.elim (fun _ => (1 : S)) (fun _ : Fin k => hPowIdentity_124))
      (Matrix.of fun i j => Sum.elim nu (fun i => coord ((E ∘ E₂) i)) i (σ j))
    simp only [of_apply] at this
    rw [this, Fintype.prod_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.prod_const_one, one_mul, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    linear_combination (-hPowIdentity_124 ^ (k + 1)) * hu (E ∘ E₂) -
      hPowIdentity_124 ^ k * (Matrix.of fun i j => Sum.elim nu (fun i => coord ((E ∘ E₂) i)) i (σ j)).det * hD +
      hPowIdentity_124 * U (E ∘ E₂) * hValueEqZero_19
  have hN : (Wf ^ p) ^ r * (Matrix.of ratFuncSubmodule).det = (Matrix.of fun i i' => A i ⬝ᵥ ν' i').det := by
    rw [← det_transpose (Matrix.of fun i i' => A i ⬝ᵥ ν' i')]
    have := det_mul_column (fun _ : Fin r => Wf ^ p) (Matrix.of ratFuncSubmodule)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
    rw [← this]
    congr 1
    ext i i'
    simp only [of_apply, transpose_apply, hR, A, ν', dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [← hcrImpl]; ring
  have lhs : (Matrix.of ratFuncSubmodule).det * T ^ p =
      D₀ ^ p * ((Matrix.of h).det * (Matrix.of fun i i' => A i ⬝ᵥ ν' i').det) := by
    rw [hMatrixEqPow_4, ← hN, hT]
    linear_combination (-((Wf ^ p) ^ r * (Matrix.of ratFuncSubmodule).det * derivationInProof_136 ^ p)) * hAdjoinMembership
  have rhs : U (E ∘ E₂) ^ p * β ^ r =
      D₀ ^ p * (β ^ r * (Matrix.of fun i j => Sum.elim ν' (h ∘ E₂) i (σ j)).det) := by
    rw [hZModEqDet]
    linear_combination (-(U (E ∘ E₂) ^ p * β ^ r)) * hAdjoinMembership
  rw [lhs, rhs, map_mul, map_mul]
  exact mul_le_mul' le_rfl monicInProof_35

theorem neron (hA : MatrixElimCondition) (hB : ValuationSubringValuationCondition_9) (hK : PrimeSubfieldCondition_33) (hC : ConePrimeCondition_13)
    (hM : InfiniteMvPolynomialCondition_3) (hN : LinearIndependentColCondition) : LiftCondition_165 := by
  intro hJImpl 𝒞 g r k b s 𝓗 σ ι K τ _ _ _ _ w Λ hL hcol p _ hp d z hz
  obtain ⟨P, hwt, hframesInProof, hrank⟩ := hcol p hp
  obtain ⟨ξ, hξ⟩ := hA hJImpl 𝒞 g r k 𝓗 σ ι K τ w Λ p
  obtain ⟨a₀, ha₀, hkerImpl⟩ := Λ.kernel
  obtain ⟨α, f₀, hunit⟩ := Λ.units
  rw [← aeval_rename] at hunit
  obtain ⟨q, hq⟩ := aevalEqOne_8 hunit
  have hq' : ∀ {S : Type} [CommRing S] (x : ι → S), Specialises w x →
      aeval (x ∘ Λ.point) (𝓗.U α) * aeval (x ∘ Λ.point) (𝒞.W f₀) * aeval (x ∘ Λ.point) (𝓗.D Λ.frame) *
        aeval x q = 1 := by
    intro S _ x hx
    have h := hq x hx
    simp only [map_mul, aeval_rename] at h
    exact h
  obtain ⟨mvPolynomialInProof_1055, hW⟩ : ∃ arithmeticRoth : MvPolynomial ι ℤ, ∀ {S : Type} [CommRing S] (x : ι → S), Specialises w x →
      aeval (x ∘ Λ.point) (𝒞.W f₀) * aeval x arithmeticRoth = 1 :=
    ⟨rename Λ.point (𝓗.U α * 𝓗.D Λ.frame) * q, by
      intro S _ x hx; simp only [map_mul, aeval_rename]; linear_combination hq' x hx⟩
  obtain ⟨hMvPolynomialSpecialises, hD⟩ : ∃ Dv : MvPolynomial ι ℤ, ∀ {S : Type} [CommRing S] (x : ι → S), Specialises w x →
      aeval (x ∘ Λ.point) (𝓗.D Λ.frame) * aeval x Dv = 1 :=
    ⟨rename Λ.point (𝓗.U α * 𝒞.W f₀) * q, by
      intro S _ x hx; simp only [map_mul, aeval_rename]; linear_combination hq' x hx⟩
  have hopen : ∀ {S : Type} [CommRing S] (x : ι → S), Specialises w x → 𝓗.AevalIsUnitCondition (x ∘ Λ.point) := by
    intro S _ x hx
    exact ⟨aevalEqZero_130 Λ hx, α, IsUnit.of_mul_eq_one
      (aeval (x ∘ Λ.point) (𝒞.W f₀) * aeval (x ∘ Λ.point) (𝓗.D Λ.frame) * aeval x q)
      (by linear_combination hq' x hx)⟩
  have hPointEqHopen : 𝓗.AevalIsUnitCondition (w ∘ Λ.point) := hopen w fun _ h => h
  have hNeInProof : ∀ j, aeval (z j ∘ Λ.point) (𝒞.W f₀ * 𝓗.D Λ.frame) ≠ 0 := by
    intro j h0
    have h1 := hq' (z j) (hz j)
    rw [map_mul] at h0
    have h2 : aeval (z j ∘ Λ.point) (𝓗.U α) * aeval (z j ∘ Λ.point) (𝒞.W f₀) * aeval (z j ∘ Λ.point) (𝓗.D Λ.frame) *
        aeval (z j) q = 0 := by
      linear_combination (aeval (z j ∘ Λ.point) (𝓗.U α) * aeval (z j) q) * h0
    exact one_ne_zero (h1.symm.trans h2)
  have hli : ∀ j, LinearIndependent (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) fun i l => aeval (z j) (row Λ P ξ mvPolynomialInProof_1055 f₀ l i) := by
    intro j
    have h := linearIndependentGtSum_2 σ _
      (hrank (z j ∘ Λ.point) (hopen _ (hz j)) f₀ Λ.frame (hNeInProof j) fun c => aeval (z j) (ξ c))
      (fun i j' => z j (Λ.ν i j') ^ p)
      (fun i i' => by
        simp only [cEqWittVector Λ (hz j)]
        split_ifs <;> simp [(Fact.out : p.Prime).ne_zero])
      (aeval (z j) mvPolynomialInProof_1055 ^ p) (pow_ne_zero _ (right_ne_zero_of_mul_eq_one (hW (z j) (hz j))))
    convert h using 1
    funext i l
    exact aevalIdentity_492 Λ P ξ mvPolynomialInProof_1055 f₀ l i (z j)
  choose col hcol using fun j => hN _ _ r _ (hli j)
  have heval : ∀ j (F : MvPolynomial ι (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p)), eval (z j) F = aeval (z j) F := fun j F => rfl
  obtain ⟨lam, hlam⟩ := hM _ ι d (fun j => (Matrix.of fun i i' => row Λ P ξ mvPolynomialInProof_1055 f₀ (col j i') i).det) z
    fun j => by rw [heval, aevalEqMatrix]; exact hcol j
  refine ⟨∑ j', C (lam j') * (Matrix.of fun i i' => row Λ P ξ mvPolynomialInProof_1055 f₀ (col j' i') i).det,
    fun j => by rw [← heval]; exact hlam j, ?_⟩
  intro S _ _ O x δ a hx hδ hint logBound_4
  obtain ⟨E, f⟩ := logBound_4
  haveI : CharP S p := charP_of_injective_algebraMap (algebraMap (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) S).injective p
  have matrixInProof_954 := pointGtRename Λ hδ
  have hPowEqMatrix := hframesInProof S (x ∘ Λ.point) (hopen x hx)
  have hCharPIdentity := hξ S x δ (CharP.cast_eq_zero S p) hx hδ
  have hu : IsUnit (x (Λ.point (.inl a₀)) * aeval (x ∘ Λ.point) (𝒞.W f₀ * 𝓗.D Λ.frame)) := by
    rw [nIdentity_53 hx (n := 1) (by simpa using ha₀)]
    refine IsUnit.of_mul_eq_one (aeval (x ∘ Λ.point) (𝓗.U α) * aeval x q) ?_
    simp only [map_mul, Int.cast_one, one_mul]
    linear_combination hq' x hx
  have hbdImpl := hC 𝒞 g 𝓗 b p P hwt S O (x ∘ Λ.point) (fun c => δ (X (Λ.point (.inl c)))) a (aevalEqZero_130 Λ hx)
    hPowEqMatrix.euler hint
  have key : ∀ j, ∃ I : Fin k → 𝓗.E, O.valuation
      ((Matrix.of fun i i' => aeval x (row Λ P ξ mvPolynomialInProof_1055 f₀ (col j i') i)).det * x (Λ.target (E, f)) ^ p) ≤
      O.valuation (x (Λ.u I) ^ p * (x (Λ.point (.inl a)) ^ (p * (𝒞.k₁ + 1) + b)) ^ r) := fun j =>
    valuationBound_121 hB O σ p
      (fun l e => P.valueImpl (x ∘ Λ.point) (fun c => δ (X (Λ.point (.inl c)))) l f₀ e)
      (fun l e => P.valueImpl (x ∘ Λ.point) (fun c => δ (X (Λ.point (.inl c)))) l f e)
      Λ.frame E (fun i j => x (Λ.ν i j)) (𝓗.isOfFinOrderEqValuationIdentity (x ∘ Λ.point) Λ.frame) (fun I => x (Λ.u I))
      (aeval (x ∘ Λ.point) (𝒞.W f₀)) (aeval (x ∘ Λ.point) (𝒞.W f)) (aeval x mvPolynomialInProof_1055)
      (aeval (x ∘ Λ.point) (𝓗.D Λ.frame)) (aeval x hMvPolynomialSpecialises) (aeval (x ∘ Λ.point) (𝓗.D E)) (x (Λ.target (E, f)))
      (x (Λ.point (.inl a)) ^ (p * (𝒞.k₁ + 1) + b)) (col j)
      (fun i i' => aeval x (row Λ P ξ mvPolynomialInProof_1055 f₀ (col j i') i)) (hW x hx) (hD x hx)
      (fun l e => by simpa only [rename_X] using hPowEqMatrix.cross _ matrixInProof_954 l f₀ f e)
      (fun i i' => by rw [aevalIdentity_492, valueIdentity_45 Λ P ξ f₀ hkerImpl hx hPowEqMatrix hu hCharPIdentity])
      (fun l e => hPowEqMatrix.cramer _ l f e Λ.frame) (fun l e => hbdImpl l f e) (aevalIdentity_875 Λ hL hPointEqHopen hx E)
      (aevalIdentity_713 Λ hx) (by rw [targetEqAeval Λ hx]; simp)
  choose I hI using key
  have hβ : (x (Λ.point (.inl a)) ^ (p * (𝒞.k₁ + 1) + b)) ^ r =
      x (Λ.point (.inl a)) ^ (p * (r * (𝒞.k₁ + 1)) + r * b) := by
    rw [← pow_mul]; congr 1; ring
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    exact ⟨Λ.frame ∘ σ ∘ .inr, by simp⟩
  · obtain ⟨j₀, -, hMulLeAdd⟩ := Finset.exists_max_image Finset.univ
      (fun j => O.valuation (x (Λ.u (I j)) ^ p * (x (Λ.point (.inl a)) ^ (p * (𝒞.k₁ + 1) + b)) ^ r))
      ⟨⟨0, hd⟩, Finset.mem_univ _⟩
    refine ⟨I j₀, ?_⟩
    simp only [Function.comp_apply, ← hβ]
    rw [map_sum, Finset.sum_mul]
    refine Valuation.map_sum_le _ fun j _ => ?_
    rw [map_mul (aeval x), aeval_C, mul_assoc, Valuation.map_mul, aevalEqMatrix]
    calc _ ≤ 1 * O.valuation (x (Λ.u (I j)) ^ p * (x (Λ.point (.inl a)) ^ (p * (𝒞.k₁ + 1) + b)) ^ r) :=
          mul_le_mul' (hK p S O (lam j)) (hI j)
      _ ≤ _ := by rw [one_mul]; exact hMulLeAdd j (Finset.mem_univ _)

end Arithmetic.AbelianHeights.ThetaNullHeight.ConeCharZeroCondition

namespace Arithmetic.AbelianHeights.ThetaNullHeight

public theorem neronKeyElim : LiftCondition_165 :=
  ConeCharZeroCondition.neron ConeCharZeroCondition.keyElim ConeCharZeroCondition.valuationMatrix ConeCharZeroCondition.haveINeZero_6
    ConeCharZeroCondition.compApplyAlgebraMap ConeCharZeroCondition.mvPolynomialInProof_103 ConeCharZeroCondition.hspanSubmodule_2

end Arithmetic.AbelianHeights.ThetaNullHeight
