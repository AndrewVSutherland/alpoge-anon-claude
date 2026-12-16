module
public import P.FixedDegreeWittMethod.CharacteristicPElimination.PrimeCharPCondition2
public import P.FixedDegreeWittMethod.CharacteristicPElimination.RenameElimInr
public import P.FixedDegreeWittMethod.CharacteristicPElimination.ElimInrDep

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic.WittVectorMethod.CharPElimination
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.WittVectorMethod.RationalPointInProof Arithmetic.WittVectorMethod.Core

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem depBound_9 {ω : ι → ℝ} {x y : ℝ} (h : x ≤ y) : submoduleDep p dep K ω x ≤ submoduleDep p dep K ω y := by
  intro Q hQ
  rw [depIffSupport] at hQ ⊢
  exact fun a ha => (hQ a ha).trans h

theorem mulMemSubmoduleDep_8 {M : Submodule K (idealMvPowerSeries K dep)} {x y : idealMvPowerSeries K dep} {s t : ℝ} (hy : y ∈ submoduleDep p dep K 1 t)
    (hx : x ∈ M * submoduleDep p dep K 1 s) : y * x ∈ M * submoduleDep p dep K 1 (s + t) := by
  refine Submodule.mul_induction_on (C := fun z => y * z ∈ M * submoduleDep p dep K 1 (s + t)) hx (fun u hu w hw => ?_)
    (fun u w hu hw => ?_)
  · rw [show y * (u * w) = u * (w * y) by ring]
    exact Submodule.mul_mem_mul hu (mulMemDep hw hy)
  · rw [mul_add]
    exact add_mem hu hw

theorem mulBoundInProof_279 {M M' N N' : Submodule K (idealMvPowerSeries K dep)} (h₁ : M ≤ M') (h₂ : N ≤ N') : M * N ≤ M' * N' :=
  Submodule.mul_le.2 fun _ hu _ hvImpl => Submodule.mul_mem_mul (h₁ hu) (h₂ hvImpl)

theorem submoduleBound_81 {n : ℕ} {κ : Type} (r : Pt p κ (idealMvPowerSeries K fun _ : ι => n)) {k k' : ℕ} (h : k ≤ k') :
    submoduleInProof_15 p K n k r ≤ submoduleInProof_15 p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ (depBound_9 (by exact_mod_cast h)))

variable [CharP K p]

theorem submoduleMapMonoLe_4 {n : ℕ} {κ : Type} (r : Pt p κ (MatrixCoeffCarrier K n ι)) (t : ℝ) {b b' : ℕ} (h : b ≤ b') :
    maximalIdealIdentity p K n t b r ≤ maximalIdealIdentity p K n t b' r :=
  Submodule.map_mono (inf_le_inf_left _ (depBound_9 (by exact_mod_cast h)))

theorem grpOverMemSubmoduleDep_31 {n : ℕ} (hn : 0 < n) (h : MvPolynomial ι K) :
    grpOver p (fun _ : ι => n) K h ∈ submoduleDep p _ K 1 h.totalDegree := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simpa using Arithmetic.WittVectorMethod.IntegerPointTransfer.grpOverMemSubmoduleDep_2 (p := p) m h 1 1 zero_le_one fun _ _ => le_rfl

theorem totalDegreeLeDen {α β : Type} (n : ℕ) (den : MvPolynomial α (WittVector p K)) :
    ∃ h : MvPolynomial α K, h.totalDegree ≤ den.totalDegree ∧
      aevalIdentityInl p K n (β := β) den = grpOver p _ K (rename Sum.inl h) := by
  haveI : ExpChar K p := ExpChar.prime (Fact.out : p.Prime)
  haveI : CharP (MatrixCoeffCarrier K n (α ⊕ β)) p := charP_of_injective_algebraMap (MvPolynomial.C_injective _ K) p
  haveI : ExpChar (MatrixCoeffCarrier K n (α ⊕ β)) p := ExpChar.prime (Fact.out : p.Prime)
  let f : WittVector p K →+* K := (iterateFrobenius K p (n - 1)).comp WittVector.constantCoeff
  refine ⟨map f den, ?_, ?_⟩
  · simp only [totalDegree]
    exact Finset.sup_mono (support_map_subset f den)
  · have key : (iterateFrobenius (MatrixCoeffCarrier K n (α ⊕ β)) p (n - 1)).comp ((WittVector.constantCoeff (p := p)).comp
        (mvPolynomialWittVector p K fun a => aevalIdentity p (fun _ : α ⊕ β => n) K (.inl a))) =
        (grpOver p (fun _ : α ⊕ β => n) K).toRingHom.comp ((rename Sum.inl).toRingHom.comp (map f)) := by
      refine MvPolynomial.ringHom_ext (fun c => ?_) (fun a => ?_)
      · simp [mvPolynomialWittVector, f, grpOver, iterateFrobenius_def, WittVector.map_coeff, MvPolynomial.algebraMap_eq]
      · simp only [RingHom.coe_comp, Function.comp_apply, mvPolynomialWittVector, coe_eval₂Hom, eval₂_X, iterateFrobenius_def,
          AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_X, rename_X, grpOver, aeval_X]
        rfl
    have := RingHom.congr_fun key den
    simp only [RingHom.coe_comp, Function.comp_apply, iterateFrobenius_def, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom] at this
    exact this

theorem pullIdentity_26 {n : ℕ} {σ α β : Type} (e : σ → α) (Q : MatrixCoeffCarrier K n σ) :
    pull p K n (fun s => (Sum.inl (e s) : α ⊕ β)) Q = pull p K n Sum.inl (pull p K n e Q) := by
  rw [pullEqRename, pullEqRename, pullEqRename, rename_rename]
  rfl

end

theorem denNum_11 : PrimeCharPCondition_107 := by
  intro n k θ a p _ K _ _ α β _ _ den num σ _ e T P Q γ A j _ hT arithmeticSubmoduleMatrix_87 hn hθ he hden hnum _ hS hP hj hQ hγ hA hV
    E k₁ k₂ hE hk₁ hk₂ I hI
  obtain ⟨-, -, -, overInProof_24, -⟩ := hT p K n
  obtain ⟨hInlInlInjective_3, hInlInlInjective_4, -, -, -⟩ := overInProof_24 (fun s => (Sum.inl (e s) : α ⊕ β)) (Sum.inl_injective.comp he)
  obtain ⟨hInlInlInjective, -, -, hInlInlInjective_2, -⟩ := overInProof_24 (Sum.inl : α → α ⊕ β) Sum.inl_injective
  obtain ⟨I', hHI_3, hI'⟩ := hInlInlInjective_4 I
  obtain ⟨h₀, hh₀, hd₀⟩ := totalDegreeLeDen (p := p) (β := β) n den
  obtain ⟨m, hm⟩ : ∃ m, m = a + θ := ⟨_, rfl⟩
  rw [← hm] at ⊢
  rw [hI', map_pow]
  set d := aevalIdentityInl p K n (β := β) den with hd
  set q := pull p K n (fun s => (Sum.inl (e s) : α ⊕ β)) Q with hq
  set a' := pull p K n (Sum.inl : α → α ⊕ β) A with ha'
  set Y := T (P ^ m) with hY
  have hdk : d ∈ submoduleDep p _ K 1 k := by
    rw [hd₀]
    exact depBound_9 (by exact_mod_cast ((totalDegree_rename_le _ _).trans hh₀).trans hden)
      (grpOverMemSubmoduleDep_31 hn _)
  have hEquivIdentity_2 : q ∈ submoduleDep p _ K 1 k := hInlInlInjective_3 1 k Q (depIffSupport.2 fun b hb => (depIffSupport_2.1 hQ b hb).le.trans hγ)
  have hSubmoduleDepIdentity_11 : a' ∈ submoduleDep p _ K 1 k := hInlInlInjective 1 k A hA
  have hDLeN : pull p K n Sum.inl (grpOver p _ K h₀) = d := by rw [hInlInlInjective_2, hd₀]
  have hNatDegreeBound : pull p K n Sum.inl (pull p K n e Q) = q := (pullIdentity_26 e Q).symm
  obtain ⟨b', hb'⟩ : ∃ b', b' = m * (k * k + 2 * k + 1) := ⟨_, rfl⟩
  obtain ⟨toAffinePoint, hbc⟩ : ∃ toAffinePoint, toAffinePoint = (2 * n * k + 2) * b' := ⟨_, rfl⟩
  obtain ⟨polynomialEqMvPolynomial, qIdentity⟩ : ∃ polynomialEqMvPolynomial, polynomialEqMvPolynomial = n * (b' - θ) + j * m + n * θ := ⟨_, rfl⟩
  have hMatrixIdentity_14 : θ ≤ m := by omega
  have hMaxEqMaxLe_2 : m ≤ b' := by rw [hb']; exact Nat.le_mul_of_pos_right m (by positivity)
  have hExpChar : θ ≤ b' := hMatrixIdentity_14.trans hMaxEqMaxLe_2
  have hjm : j * m * k ≤ k * k * m := by nlinarith [Nat.mul_le_mul_right (m * k) hj]
  have hVv : EvalCondition p K n den num (d ^ (j * m) * q ^ m - a' ^ m * P ^ m) := by
    intro S _ _ x h0 hrel
    have h := hV S x h0 hrel
    rw [map_sub, sub_eq_zero, map_mul, map_mul, map_pow] at h
    rw [map_sub, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, pow_mul, ← mul_pow, h, mul_pow, sub_self]
  have hNatDegreeIdentity_7 : d ^ (j * m) * q ^ m - a' ^ m * P ^ m ∈ submoduleDep p _ K 1 b' := by
    refine Submodule.sub_mem _ (depBound_9 ?_ (mulMemDep (powMemDep hdk _) (powMemDep hEquivIdentity_2 _)))
      (depBound_9 ?_ (mulMemDep (powMemDep hSubmoduleDepIdentity_11 _) (powMemDep hP _)))
    · have : j * m * k + m * k ≤ b' := by rw [hb']; nlinarith
      have := (Nat.cast_le (α := ℝ)).2 this
      push_cast at this ⊢
      linarith
    · have : m * k + m * k ≤ b' := by rw [hb']; nlinarith
      have := (Nat.cast_le (α := ℝ)).2 this
      push_cast at this ⊢
      linarith
  have hT₁ : T (d ^ (j * m) * q ^ m) = d ^ (j * m) * q ^ m * d ^ (n * θ) := by
    have h := hS.pull (grpOver p _ K h₀ ^ (j * m) * pull p K n e Q ^ m) 1
    rw [mul_one, hS.one, map_mul, map_pow, map_pow, hDLeN, hNatDegreeBound] at h
    exact h
  have hT₂ : T (a' ^ m * P ^ m) = a' ^ m * Y := by
    have h := hS.pull (A ^ m) (P ^ m)
    rw [map_pow] at h
    exact h
  have hRelIdentity_5 := hS.maximalIdealIdentity b' _ hExpChar hNatDegreeIdentity_7 hVv
  have hsplit : d ^ (n * (b' - θ)) * T (d ^ (j * m) * q ^ m - a' ^ m * P ^ m) =
      d ^ polynomialEqMvPolynomial * q ^ m - (d ^ (n * (b' - θ)) * a' ^ m) * Y := by
    rw [map_sub, hT₁, hT₂, qIdentity, pow_add, pow_add]
    ring
  rw [hsplit] at hRelIdentity_5
  have connectedComponentInInProof_2 : d ^ (n * (b' - θ)) * a' ^ m ∈ submoduleDep p _ K 1 toAffinePoint := by
    refine depBound_9 ?_ (mulMemDep (powMemDep hdk _) (powMemDep hSubmoduleDepIdentity_11 _))
    have h1 : n * (b' - θ) * k + m * k ≤ toAffinePoint := by
      have : n * (b' - θ) ≤ n * b' := Nat.mul_le_mul_left n (Nat.sub_le _ _)
      rw [hbc]; nlinarith
    have := (Nat.cast_le (α := ℝ)).2 h1
    push_cast at this ⊢
    linarith
  have hOneLeExp : θ - 1 + 1 = θ := by omega
  have hbig : maximalIdealIdentity p K n θ b' (rel p K n den num) * submoduleDep p _ K 1 (b' + n * k * b' : ℕ) ≤
      maximalIdealIdentity p K n ((θ - 1 + 1 : ℕ) : ℝ) toAffinePoint (rel p K n den num) * submoduleDep p _ K 1 toAffinePoint := by
    rw [hOneLeExp]
    refine mulBoundInProof_279 (submoduleMapMonoLe_4 _ _ ?_) (depBound_9 ?_)
    · rw [hbc]
      exact Nat.le_mul_of_pos_left b' (by omega)
    · have : b' + n * k * b' ≤ toAffinePoint := by
        rw [hbc, show (2 * n * k + 2) * b' = (b' + n * k * b') + (b' + n * k * b') by ring]
        exact Nat.le_add_right _ _
      exact_mod_cast this
  have hout := arithmeticSubmoduleMatrix_87 hT p K n α β den num k polynomialEqMvPolynomial (θ - 1) toAffinePoint (q ^ m) (d ^ (n * (b' - θ)) * a' ^ m) Y I' hn hden hnum
    connectedComponentInInProof_2 (hbig hRelIdentity_5) (by rw [hHI_3]; rw [Nat.cast_sub (by omega), Nat.cast_one]; exact hI)
  rw [hOneLeExp, ← hd] at hout
  have hMulEqBy_140 : polynomialEqMvPolynomial * θ ≤ E := by
    refine le_trans ?_ hE
    have h1 : polynomialEqMvPolynomial = n * b' + j * m := by
      rw [qIdentity, show n * (b' - θ) + j * m + n * θ = n * (b' - θ + θ) + j * m by ring, Nat.sub_add_cancel hExpChar]
    have h2 : j * m ≤ b' := by
      rw [hb', mul_comm j m]
      exact Nat.mul_le_mul_left m (hj.trans (by linarith only [Nat.zero_le (k * k)]))
    have h3 : (n * b' + j * m) * θ ≤ (n + 1) * b' * θ := by
      refine Nat.mul_le_mul_right θ ?_
      rw [add_mul, one_mul]
      exact Nat.add_le_add_left h2 _
    rw [h1, arithmeticSubmoduleMatrix_17, ← hm]
    simpa [hb'] using h3
  have hpad := mulMemSubmoduleDep_8 (powMemDep hdk (E - polynomialEqMvPolynomial * θ)) hout
  rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hMulEqBy_140] at hpad
  have hcast : ((θ - 1 : ℕ) : ℝ) = (θ : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  refine mulBoundInProof_279 (sup_le_sup ?_ (submoduleBound_81 _ ?_)) (depBound_9 ?_) hpad
  · apply le_of_eq
    rw [submoduleInProof_193, hcast, hY, hm]
  · have h1 : (k + 2) * toAffinePoint = arithmeticSubmoduleMatrix_16 n k θ a := by rw [arithmeticSubmoduleMatrix_16, ← hm, hbc, hb']; ring
    calc toAffinePoint ≤ (k + 2) * toAffinePoint := Nat.le_mul_of_pos_left toAffinePoint (by omega)
      _ = arithmeticSubmoduleMatrix_16 n k θ a := h1
      _ ≤ arithmeticSubmoduleMatrix_16 n k θ a + k * E := Nat.le_add_right    _ _
      _ ≤ k₁ := hk₁
      _ ≤ k₂ := hk₂
  · have h1 : (k + 2) * toAffinePoint = arithmeticSubmoduleMatrix_16 n k θ a := by rw [arithmeticSubmoduleMatrix_16, ← hm, hbc, hb']; ring
    have hAlgebraMapEqBy_34 : E = polynomialEqMvPolynomial * θ + (E - polynomialEqMvPolynomial * θ) := (Nat.add_sub_cancel' hMulEqBy_140).symm
    have h2 : ((k + 2) * toAffinePoint + k * polynomialEqMvPolynomial * θ : ℕ) + (E - polynomialEqMvPolynomial * θ : ℕ) * k ≤ k₁ := by
      have e : (k + 2) * toAffinePoint + k * polynomialEqMvPolynomial * θ + (E - polynomialEqMvPolynomial * θ) * k = arithmeticSubmoduleMatrix_16 n k θ a + k * E := by
        rw [← h1]
        conv_rhs => rw [hAlgebraMapEqBy_34]
        ring
      rw [e]
      exact hk₁
    have := (Nat.cast_le (α := ℝ)).2 h2
    push_cast at this ⊢
    linarith

end Arithmetic.WittVectorMethod.CharPElimination
