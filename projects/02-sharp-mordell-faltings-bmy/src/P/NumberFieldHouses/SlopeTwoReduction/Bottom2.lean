import P.NumberFieldHouses.SlopeTwoReduction.SymbolUse

open scoped BigOperators
noncomputable section
namespace Arithmetic.Flat.SlopeTwoReduction
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.AllDegreesForm
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

namespace PrimeMvPolynomialCondition_32

variable {p : ℕ} [Fact p.Prime] {ι : Type}

def bottomImpl (l : ι) : elimInr (fun _ : ι => 2) := ⟨(l, 0), by norm_num⟩

theorem elimInrGt_5 : Function.Injective (bottomImpl : ι → elimInr (fun _ : ι => 2)) := fun l l' h => by
  simpa [bottomImpl] using congrArg (fun v : elimInr (fun _ : ι => 2) => v.1.1) h

theorem fIdentity_12 {R : Type} [CommRing R] {f g : MvPolynomial ι ℤ →+* R} (h : ∀ l, f (X l) = g (X l)) :
    f = g :=
  MvPolynomial.ringHom_ext (fun c => RingHom.congr_fun (RingHom.ext_int (f.comp C) (g.comp C)) c) h

theorem depBound {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') :
    submoduleDep p (fun _ : ι => 2) (PrimeFieldClosure p) ω γ ≤ submoduleDep p (fun _ : ι => 2) (PrimeFieldClosure p) ω γ' :=
  fun _ hQ => depIffSupport.2 fun a ha => (depIffSupport.1 hQ a ha).trans h

theorem depMembership_2 {ω : ι → ℝ} {γ : ℝ} (h : 0 ≤ γ) : (1 : ExpSymSubmoduleValuationSubringData p 2 ι) ∈ submoduleDep p _ (PrimeFieldClosure p) ω γ := by
  classical
  refine depIffSupport.2 fun a ha => ?_
  have ha0 : a = 0 := by
    by_contra h'
    exact (mem_support_iff.1 ha) (by simp [coeff_one, Ne.symm h'])
  subst ha0
  simpa [asIdealEqP] using h

theorem prodMemDep {σ : Type} (S : Finset σ) {ω : ι → ℝ} (f : σ → ExpSymSubmoduleValuationSubringData p 2 ι) (c : σ → ℝ)
    (h : ∀ s ∈ S, f s ∈ submoduleDep p _ (PrimeFieldClosure p) ω (c s)) : ∏ s ∈ S, f s ∈ submoduleDep p _ (PrimeFieldClosure p) ω (∑ s ∈ S, c s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using depMembership_2 (p := p) (ω := ω) le_rfl
  | insert s S hs ih =>
    rw [Finset.prod_insert hs, Finset.sum_insert hs]
    exact mulMemDep (h s (Finset.mem_insert_self s S)) (ih fun t ht => h t (Finset.mem_insert_of_mem ht))

theorem symbolEqRename (g : MvPolynomial ι ℤ) :
    (symbol p 2 g).coeff 0 = rename bottomImpl (map (Int.castRingHom (PrimeFieldClosure p)) g) := by
  have h : (WittVector.constantCoeff (p := p) (R := ExpSymSubmoduleValuationSubringData p 2 ι)).comp
      (eval₂Hom (Int.castRingHom _) (aevalIdentity p (fun _ : ι => 2) (PrimeFieldClosure p))) =
      (rename bottomImpl : MvPolynomial ι (PrimeFieldClosure p) →ₐ[PrimeFieldClosure p] ExpSymSubmoduleValuationSubringData p 2 ι).toRingHom.comp (map (Int.castRingHom (PrimeFieldClosure p))) :=
    fIdentity_12 fun l => by simp [aevalIdentity, bottomImpl, WittVector.constantCoeff_apply]
  have := RingHom.congr_fun h g
  simp only [RingHom.coe_comp, Function.comp_apply, coe_eval₂Hom, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    WittVector.constantCoeff_apply] at this
  exact this

theorem symbolIdentity_4 (g : MvPolynomial ι ℤ) : (symbol p 2 g).coeff 0 ^ p = mvPolynomialSubfield p 2 g := by
  have : CharP (ExpSymSubmoduleValuationSubringData p 2 ι) p := charP_of_injective_algebraMap (MvPolynomial.C_injective _ (PrimeFieldClosure p)) p
  have h : (frobenius (ExpSymSubmoduleValuationSubringData p 2 ι) p).comp
      ((rename bottomImpl : MvPolynomial ι (PrimeFieldClosure p) →ₐ[PrimeFieldClosure p] ExpSymSubmoduleValuationSubringData p 2 ι).toRingHom.comp (map (Int.castRingHom (PrimeFieldClosure p)))) =
      (grpOver p (fun _ : ι => 2) (PrimeFieldClosure p)).toRingHom.comp (map (Int.castRingHom (PrimeFieldClosure p))) :=
    fIdentity_12 fun l => by simp [grpOver, aevalIdentity, bottomImpl, frobenius_def]
  rw [symbolEqRename]
  simpa [frobenius_def, mvPolynomialSubfield] using RingHom.congr_fun h g

theorem finsuppEqSum_27 (ω : ι → ℝ) (d : ι →₀ ℕ) :
    asIdealEqP p ω (Finsupp.mapDomain bottomImpl d) = (d.sum fun l n => (n : ℝ) * ω l) / p := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [asIdealEqP, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_smul])]
  simp only [natDegreeBound, bottomImpl, Finsupp.sum, Finset.sum_div, nsmul_eq_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  field_simp
  ring

theorem symbolMemSubmoduleDep_5 (ω : ι → ℝ) (g : MvPolynomial ι ℤ) (c : ℝ)
    (h : ∀ d ∈ g.support, (d.sum fun l n => (n : ℝ) * ω l) ≤ c) :
    (symbol p 2 g).coeff 0 ∈ submoduleDep p _ (PrimeFieldClosure p) ω (c / p) := by
  classical
  rw [symbolEqRename]
  refine depIffSupport.2 fun a ha => ?_
  rw [support_rename_of_injective elimInrGt_5] at ha
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 ha
  rw [finsuppEqSum_27]
  exact div_le_div_of_nonneg_right (h d (support_map_subset _ _ hd)) (Nat.cast_nonneg p)

theorem symbolMemSubmoduleDep_6 (g : MvPolynomial ι ℤ) (hg : g.totalDegree ≤ 2) :
    (symbol p 2 g).coeff 0 ∈ submoduleDep p _ (PrimeFieldClosure p) 1 (2 / p) := by
  refine symbolMemSubmoduleDep_5 1 g 2 fun d hd => ?_
  have h := (le_totalDegree hd).trans hg
  have : ((d.sum fun _ e => e : ℕ) : ℝ) ≤ 2 := by exact_mod_cast h
  simpa [Finsupp.sum] using this

theorem symbolMemSubmoduleDep_3 (w : ι → ℕ) (g : MvPolynomial ι ℤ) (m : ℕ)
    (hg : g.IsWeightedHomogeneous w m) :
    (symbol p 2 g).coeff 0 ∈ submoduleDep p _ (PrimeFieldClosure p) (fun l => (w l : ℝ)) (m / p) := by
  refine symbolMemSubmoduleDep_5 _ g m fun d hd => le_of_eq ?_
  have h := hg (mem_support_iff.1 hd)
  rw [Finsupp.weight_apply] at h
  rw [← h]
  simp [Finsupp.sum]


section IndexMatrixCondition
variable (p) {σ 𝒲 κ : Type} [Fintype σ] (w : ι → ℕ) (g : σ → MvPolynomial ι ℤ) (m : σ → ℕ) (o : 𝒲 → σ → ℝ)
  (D : ℕ) (E : ℝ) (V : 𝒲 → ℝ)

def submoduleSubfield_53 (t : ℕ) : Submodule (PrimeFieldClosure p) (ExpSymSubmoduleValuationSubringData p 2 ι) :=
  ⨆ (a : σ → ℕ) (_ : ∑ s, a s ≤ t * (p * D)) (_ : ∀ v, (t : ℝ) * (V v * p) ≤ ∑ s, a s * o v s),
    Submodule.span (PrimeFieldClosure p) {∏ s, (symbol p 2 (g s)).coeff 0 ^ a s} *
      (submoduleDep p _ _ 1 (t * D) ⊓ submoduleDep p _ _ (fun l => (w l : ℝ)) (t * E - (∑ s, a s * m s : ℕ) / p))

def mvPolynomialInProof_297 (ρ : κ → MvPolynomial ι ℤ) (c : ℝ) : Submodule (PrimeFieldClosure p) (ExpSymSubmoduleValuationSubringData p 2 ι) :=
  submoduleInProof_15 p (PrimeFieldClosure p) 2 D (fun i => symbol p 2 (ρ i)) * submoduleDep p _ _ 1 c
end IndexMatrixCondition

variable {σ 𝒲 κ : Type} [Fintype σ] {w : ι → ℕ} {g : σ → MvPolynomial ι ℤ} {m : σ → ℕ} {o : 𝒲 → σ → ℝ}
  {D : ℕ} {E : ℝ} {V : 𝒲 → ℝ}

theorem submoduleSubfieldBound_11 : submoduleSubfield_25 p w g m o D E V ≤ submoduleSubfield_53 p w g m o D E V 1 := by
  refine iSup_le fun a => iSup_le fun h₁ => iSup_le fun h₂ => ?_
  refine le_iSup_of_le a (le_iSup_of_le (by simpa using h₁) (le_iSup_of_le (fun v => by simpa using h₂ v) ?_))
  simp

theorem submoduleSubfieldMembership : (1 : ExpSymSubmoduleValuationSubringData p 2 ι) ∈ submoduleSubfield_53 p w g m o D E V 0 := by
  refine Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem (by simp)
    (Submodule.mem_iSup_of_mem (fun v => by simp) ?_))
  exact Submodule.mem_span_singleton_mul.2
    ⟨1, Submodule.mem_inf.2 ⟨depMembership_2 (by simp), depMembership_2 (by simp)⟩, by simp⟩

theorem submoduleSubfieldBound_10 (i j : ℕ) :
    submoduleSubfield_53 p w g m o D E V i * submoduleSubfield_53 p w g m o D E V j ≤ submoduleSubfield_53 p w g m o D E V (i + j) := by
  simp only [submoduleSubfield_53, Submodule.iSup_mul, Submodule.mul_iSup, iSup_le_iff]
  intro b hb₁ hb₂ a ha₁ ha₂
  refine Submodule.mul_le.2 fun x hx y hy => ?_
  obtain ⟨q, hq, rfl⟩ := Submodule.mem_span_singleton_mul.1 hx
  obtain ⟨q', hq', rfl⟩ := Submodule.mem_span_singleton_mul.1 hy
  obtain ⟨hq₁, hq₂⟩ := Submodule.mem_inf.1 hq
  obtain ⟨realInProof_85, hGrpOverIdentity_8⟩ := Submodule.mem_inf.1 hq'
  refine Submodule.mem_iSup_of_mem (a + b) (Submodule.mem_iSup_of_mem ?_ (Submodule.mem_iSup_of_mem ?_ ?_))
  · simp only [Pi.add_apply, Finset.sum_add_distrib]
    calc _ ≤ i * (p * D) + j * (p * D) := add_le_add ha₁ hb₁
      _ = (i + j) * (p * D) := by ring
  · intro v
    have h₁ := ha₂ v
    have h₂ := hb₂ v
    simp only [Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]
    linarith
  · refine Submodule.mem_span_singleton_mul.2 ⟨q * q', Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
    · exact depBound (le_of_eq (by push_cast; ring)) (mulMemDep hq₁ realInProof_85)
    · refine depBound (le_of_eq ?_) (mulMemDep hq₂ hGrpOverIdentity_8)
      simp only [Pi.add_apply, Nat.cast_sum, Nat.cast_mul, Nat.cast_add, add_mul, Finset.sum_add_distrib]
      ring
    · simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
      ring

theorem submoduleSubfieldLeSubmoduleDep (hg : ∀ s, (g s).totalDegree ≤ 2) (t : ℕ) :
    submoduleSubfield_53 p w g m o D E V t ≤ submoduleDep p _ (PrimeFieldClosure p) 1 (3 * t * D) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  refine iSup_le fun a => iSup_le fun h₁ => iSup_le fun _ => fun x hx => ?_
  obtain ⟨q, hq, rfl⟩ := Submodule.mem_span_singleton_mul.1 hx
  have hG := prodMemDep (p := p) Finset.univ (ω := 1) (fun s => (symbol p 2 (g s)).coeff 0 ^ a s)
    (fun s => a s * (2 / p)) fun s _ => powMemDep (symbolMemSubmoduleDep_6 (g s) (hg s)) (a s)
  refine depBound ?_ (mulMemDep hG (Submodule.mem_inf.1 hq).1)
  have h₁' : (∑ s, (a s : ℝ)) ≤ t * (p * D) := by exact_mod_cast h₁
  rw [← Finset.sum_mul]
  have h₂ : (∑ s, (a s : ℝ)) * (2 / p) ≤ 2 * t * D :=
    calc (∑ s, (a s : ℝ)) * (2 / p) ≤ (t * (p * D)) * (2 / p) := mul_le_mul_of_nonneg_right h₁' (by positivity)
      _ = 2 * t * D := by field_simp
  have h₃ : (0 : ℝ) ≤ t * D := by positivity
  linarith

theorem mulMemMvPolynomial_4 {ρ : κ → MvPolynomial ι ℤ} {c d : ℝ} {r q : ExpSymSubmoduleValuationSubringData p 2 ι} (hr : r ∈ mvPolynomialInProof_297 p D ρ c)
    (hq : q ∈ submoduleDep p _ (PrimeFieldClosure p) 1 d) : r * q ∈ mvPolynomialInProof_297 p D ρ (c + d) := by
  have : mvPolynomialInProof_297 p D ρ c * submoduleDep p _ (PrimeFieldClosure p) 1 d ≤ mvPolynomialInProof_297 p D ρ (c + d) := by
    rw [mvPolynomialInProof_297, mul_assoc]
    exact mul_le_mul' le_rfl (Submodule.mul_le.2 fun x hx y hy => mulMemDep hx hy)
  exact this (Submodule.mul_mem_mul hr hq)

theorem mvPolynomialBound_48 {ρ : κ → MvPolynomial ι ℤ} {c c' : ℝ} (h : c ≤ c') : mvPolynomialInProof_297 p D ρ c ≤ mvPolynomialInProof_297 p D ρ c' :=
  mul_le_mul' le_rfl (depBound h)

theorem mvPolynomialLeSubmodule_2 {ρ : κ → MvPolynomial ι ℤ} {k : ℕ} (hk : D ≤ k) {c : ℝ} (hc : c ≤ k) :
    mvPolynomialInProof_297 p D ρ c ≤ submoduleInProof_57 p 2 k ρ :=
  mul_le_mul' (Submodule.map_mono (inf_le_inf_left _ (depBound (by exact_mod_cast hk)))) (depBound hc)

theorem comapLinearMap (hg : ∀ s, (g s).totalDegree ≤ 2) {ρ : κ → MvPolynomial ι ℤ} {x : ExpSymSubmoduleValuationSubringData p 2 ι}
    (hx : x ∈ submoduleDep p _ (PrimeFieldClosure p) 1 D) (hx' : x ∈ submoduleSubfield_25 p w g m o D E V ⊔ submoduleInProof_57 p 2 D ρ) (t : ℕ) :
    x ^ t ∈ submoduleSubfield_53 p w g m o D E V t ⊔ mvPolynomialInProof_297 p D ρ (3 * t * D) := by
  induction t with
  | zero => exact Submodule.mem_sup_left (by simpa using submoduleSubfieldMembership)
  | succ t ih =>
    obtain ⟨n, hn, r, hr, hnr⟩ := Submodule.mem_sup.1 ih
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 hx'
    have hz' : z ∈ mvPolynomialInProof_297 p D ρ D := hz
    have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg D
    have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have h₁ : n * y ∈ submoduleSubfield_53 p w g m o D E V (t + 1) := submoduleSubfieldBound_10 t 1 (Submodule.mul_mem_mul hn (submoduleSubfieldBound_11 hy))
    have h₂ : z * n ∈ mvPolynomialInProof_297 p D ρ (3 * ((t + 1 : ℕ) : ℝ) * D) :=
      mvPolynomialBound_48 (by push_cast; nlinarith) (mulMemMvPolynomial_4 hz' (submoduleSubfieldLeSubmoduleDep hg t hn))
    have h₃ : r * x ∈ mvPolynomialInProof_297 p D ρ (3 * ((t + 1 : ℕ) : ℝ) * D) :=
      mvPolynomialBound_48 (by push_cast; nlinarith) (mulMemMvPolynomial_4 hr hx)
    have e : x ^ (t + 1) = n * y + (z * n + r * x) := by
      rw [pow_succ, ← hnr, ← hyz]
      ring
    rw [e]
    exact add_mem (Submodule.mem_sup_left h₁) (add_mem (Submodule.mem_sup_right h₂) (Submodule.mem_sup_right h₃))

theorem submoduleSubfieldLeUse {g : Fin 6 → MvPolynomial ι ℤ} {m : Fin 6 → ℕ} {o : 𝒲 → Fin 6 → ℝ}
    (ho : ∀ v s, 0 ≤ o v s) (hg : ∀ s, (g s).totalDegree ≤ 2 ∧ (g s).IsWeightedHomogeneous w (m s)) {T k E' : ℕ}
    (hE : T * E ≤ E') (hk : 3 * T * D + 12 ≤ k) {use : Finset (Fin 6 → Fin (T * D + 1))}
    (hUseEqUniv : ∀ ψ, (∀ v, T * V v - ∑ s, o v s ≤ ∑ s, (ψ s : ℕ) * o v s) → ψ ∈ use) :
    submoduleSubfield_53 p w g m o D E V T ≤ ⨆ ψ ∈ use, Submodule.span (PrimeFieldClosure p) {mvPolynomialSubfield p 2 (∏ s, g s ^ (ψ s : ℕ))} *
      (submoduleDep p _ _ 1 k ⊓ submoduleDep p _ _ (fun l => (w l : ℝ)) ((E' : ℝ) - (∑ s, (ψ s : ℕ) * m s : ℕ))) := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 hp0
  refine iSup_le fun a => iSup_le fun h₁ => iSup_le fun h₂ => fun x hx => ?_
  obtain ⟨q, hq, rfl⟩ := Submodule.mem_span_singleton_mul.1 hx
  obtain ⟨hq₁, hq₂⟩ := Submodule.mem_inf.1 hq
  have hψ : ∀ s, a s / p < T * D + 1 := fun s => Nat.lt_succ_of_le (Nat.div_le_of_le_mul (by
    calc a s ≤ ∑ s, a s := Finset.single_le_sum (fun s _ => Nat.zero_le (a s)) (Finset.mem_univ s)
      _ ≤ T * (p * D) := h₁
      _ = p * (T * D) := by ring))
  let ψ : Fin 6 → Fin (T * D + 1) := fun s => ⟨a s / p, hψ s⟩
  have hdivImpl : ∀ s, a s = p * (ψ s : ℕ) + a s % p := fun s => (Nat.div_add_mod (a s) p).symm
  have hr : ∀ s, ((a s % p : ℕ) : ℝ) ≤ p := fun s => by exact_mod_cast (Nat.mod_lt _ hp0).le
  have hmem : ψ ∈ use := hUseEqUniv ψ fun v => by
    have hle : ∑ s, (a s : ℝ) * o v s ≤ p * (∑ s, ((ψ s : ℕ) : ℝ) * o v s + ∑ s, o v s) := by
      rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun s _ => ?_
      have ha : (a s : ℝ) = p * ((ψ s : ℕ) : ℝ) + ((a s % p : ℕ) : ℝ) := by exact_mod_cast hdivImpl s
      have := mul_le_mul_of_nonneg_right (hr s) (ho v s)
      rw [ha, add_mul]
      linarith
    have h₃ : (p : ℝ) * (T * V v) ≤ p * (∑ s, ((ψ s : ℕ) : ℝ) * o v s + ∑ s, o v s) :=
      calc (p : ℝ) * (T * V v) = T * (V v * p) := by ring
        _ ≤ _ := h₂ v
        _ ≤ _ := hle
    have h₄ := le_of_mul_le_mul_left h₃ hp
    linarith
  refine Submodule.mem_iSup_of_mem ψ (Submodule.mem_iSup_of_mem hmem ?_)
  refine Submodule.mem_span_singleton_mul.2
    ⟨(∏ s, (symbol p 2 (g s)).coeff 0 ^ (a s % p)) * q, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine depBound ?_ (mulMemDep (prodMemDep Finset.univ _ (fun s => ((a s % p : ℕ) : ℝ) * (2 / p))
      fun s _ => powMemDep (symbolMemSubmoduleDep_6 (g s) (hg s).1) _) hq₁)
    have hr2Impl : ∀ s, ((a s % p : ℕ) : ℝ) * (2 / p) ≤ 2 := fun s =>
      calc ((a s % p : ℕ) : ℝ) * (2 / p) ≤ p * (2 / p) := mul_le_mul_of_nonneg_right (hr s) (by positivity)
        _ = 2 := by field_simp
    have hsum : ∑ s : Fin 6, ((a s % p : ℕ) : ℝ) * (2 / p) ≤ 12 :=
      calc _ ≤ ∑ _s : Fin 6, (2 : ℝ) := Finset.sum_le_sum fun s _ => hr2Impl s
        _ = 12 := by norm_num
    have hk' : (3 * T * D + 12 : ℝ) ≤ k := by exact_mod_cast hk
    have conjInProof_3 : (0 : ℝ) ≤ T * D := by positivity
    linarith
  · refine depBound ?_ (mulMemDep (prodMemDep Finset.univ _ (fun s => ((a s % p : ℕ) : ℝ) * (m s / p))
      fun s _ => powMemDep (symbolMemSubmoduleDep_3 w (g s) (m s) (hg s).2) _) hq₂)
    have hsplit : ((∑ s, a s * m s : ℕ) : ℝ) =
        p * ((∑ s, (ψ s : ℕ) * m s : ℕ) : ℝ) + ∑ s, ((a s % p : ℕ) : ℝ) * m s := by
      have : ∑ s, a s * m s = p * ∑ s, (ψ s : ℕ) * m s + ∑ s, (a s % p) * m s := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        conv_lhs => rw [hdivImpl s]
        ring
      rw [this]
      push_cast
      ring
    have hSumIdentity_40 : ∑ s, ((a s % p : ℕ) : ℝ) * (m s / p) = (∑ s, ((a s % p : ℕ) : ℝ) * m s) / p := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [hsplit, hSumIdentity_40]
    have key : (∑ s, ((a s % p : ℕ) : ℝ) * m s) / p + (T * E - (p * ((∑ s, (ψ s : ℕ) * m s : ℕ) : ℝ) +
        ∑ s, ((a s % p : ℕ) : ℝ) * m s) / p) = T * E - ((∑ s, (ψ s : ℕ) * m s : ℕ) : ℝ) := by
      field_simp
      ring
    linarith
  · have hpowImpl : ∀ s, (symbol p 2 (g s)).coeff 0 ^ a s =
        mvPolynomialSubfield p 2 (g s) ^ (ψ s : ℕ) * (symbol p 2 (g s)).coeff 0 ^ (a s % p) := fun s => by
      rw [← symbolIdentity_4, ← pow_mul, ← pow_add, ← hdivImpl s]
    have hb : mvPolynomialSubfield p 2 (∏ s, g s ^ (ψ s : ℕ)) = ∏ s, mvPolynomialSubfield p 2 (g s) ^ (ψ s : ℕ) := by
      simp only [mvPolynomialSubfield, map_prod, map_pow]
    rw [hb, Finset.prod_congr rfl fun s _ => hpowImpl s, Finset.prod_mul_distrib]
    ring

end PrimeMvPolynomialCondition_32

open PrimeMvPolynomialCondition_32 in
theorem useMulPow : PrimeMvPolynomialCondition_32 := by
  intro p _ ι κ 𝒲 w ρ g m o D T k E' E V Λ P use ho hg hΛ hmem hE hk hUseEqUniv
  have hx := comapLinearMap (fun s => (hg s).1) hΛ hmem T
  have hpowImpl : mvPolynomialSubfield p 2 (Λ ^ T) * P ^ T = (mvPolynomialSubfield p 2 Λ * P) ^ T := by
    rw [mul_pow]
    simp only [mvPolynomialSubfield, map_pow]
  unfold InfinitePlaceFinitePlaceCondition
  rw [hpowImpl]
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · rw [pow_zero]
    exact Submodule.mem_sup_left (submoduleSubfieldLeUse ho hg hE hk hUseEqUniv submoduleSubfieldMembership)
  · have hValueEqZero_19 : D ≤ k := by nlinarith
    have hc : (3 * (T : ℝ) *    D) ≤ k := by exact_mod_cast (by omega : 3 * T * D ≤ k)
    exact sup_le_sup (submoduleSubfieldLeUse   ho hg hE hk hUseEqUniv) (mvPolynomialLeSubmodule_2 hValueEqZero_19 hc) hx

end Arithmetic.Flat.SlopeTwoReduction
