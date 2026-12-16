import Mathlib
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights.P.submoduleInProof_4
open Module Submodule

theorem linearIndependentMemSubmodule {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (Λ : AddSubgroup E)
    (d : DiscreteTopology Λ) (s : span ℝ (Λ : Set E) = ⊤) :
    ∃ b : Basis (Fin (finrank ℝ E)) ℝ E, ∀ z, z ∈ Λ ↔ ∀ i, ∃ n : ℤ, (n : ℝ) = b.repr z i := by
  let L : Submodule ℤ E := AddSubgroup.toIntSubmodule Λ
  have : DiscreteTopology L := d
  have : IsZLattice ℝ L := ⟨s⟩
  have := ZLattice.module_free ℝ L
  have := ZLattice.module_finite ℝ L
  let b := Module.finBasisOfFinrankEq ℤ L (ZLattice.rank ℝ L)
  refine ⟨b.ofZLatticeBasis ℝ L, fun z => ?_⟩
  have h := (b.ofZLatticeBasis ℝ L).mem_span_iff_repr_mem ℤ z
  rw [Basis.ofZLatticeBasis_span] at h
  exact h

variable {E G ι : Type} [AddCommGroup E] [AddCommGroup G] {Λ : AddSubgroup E} {u : AddSubgroup (E × G)}

theorem aevalIff (k : (∀ z, (z, 0) ∈ u ↔ z ∈ Λ) ∧ ∀ a, (0, a) ∈ u → a = 0) {z : E} {a : G} (h : (z, a) ∈ u) : a = 0 ↔ z ∈ Λ :=
  ⟨fun e => (k.1 z).1 (e ▸ h), fun m => k.2 a (by simpa using u.sub_mem h ((k.1 z).2 m))⟩

theorem statement_eq_proof_type (k : (∀ z, (z, 0) ∈ u ↔ z ∈ Λ) ∧ ∀ a, (0, a) ∈ u → a = 0) {z z' : E} {a a' : G} (h : (z, a) ∈ u)
    (h' : (z', a') ∈ u) : a = a' ↔ z - z' ∈ Λ := sub_eq_zero.symm.trans (aevalIff k (u.sub_mem h h'))

theorem iffAevalIffNsmulMem (k : (∀ z, (z, 0) ∈ u ↔ z ∈ Λ) ∧ ∀ a, (0, a) ∈ u → a = 0) {z : E} {a : G} (h : (z, a) ∈ u) (l : ℕ) :
    l • a = 0 ↔ l • z ∈ Λ := aevalIff k (u.nsmul_mem h l)

variable [Module ℝ E] (b : Basis ι ℝ E)

theorem logLeFinrank [Fintype ι] (hb : ∀ z, z ∈ Λ ↔ ∀ i, ∃ n : ℤ, (n : ℝ) = b.repr z i) (gEqInl : ∀ a, ∃ z, (z, a) ∈ u)
    (k : (∀ z, (z, 0) ∈ u ↔ z ∈ Λ) ∧ ∀ a, (0, a) ∈ u → a = 0) (tor : ∀ z (n : ℕ), n ≠ 0 → n • z ∈ Λ → ∃ a, (z, a) ∈ u)
    {l : ℕ} (analyticAtInProof : l ≠ 0) : {a : G | l • a = 0}.encard = (l ^ Fintype.card ι : ℕ) := by
  classical
  have mulMemToSubmodule : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.2 analyticAtInProof
  obtain ⟨z, hz⟩ : ∃ z : (ι → Fin l) → E, ∀ c i, b.repr (z c) i = ((c i : ℕ) : ℝ) / l :=
    ⟨fun c => b.equivFun.symm fun i => ((c i : ℕ) : ℝ) / l, fun c i => congrFun (b.equivFun.apply_symm_apply _) i⟩
  have isHomogeneousDvdCastRingHom : ∀ c, l • z c ∈ Λ := fun c => (hb _).2 fun i => ⟨(c i : ℕ), by
    rw [map_nsmul, Finsupp.smul_apply, hz, nsmul_eq_mul, mul_div_cancel₀ _ mulMemToSubmodule, Int.cast_natCast]⟩
  choose f hf using fun c => tor (z c) l analyticAtInProof (isHomogeneousDvdCastRingHom c)
  have inj : Function.Injective f := fun c c' e => funext fun i => by
    obtain ⟨n, hn⟩ := (hb _).1 ((statement_eq_proof_type k (hf c) (hf c')).1 e) i
    rw [map_sub, Finsupp.sub_apply, hz, hz, ← sub_div, eq_div_iff mulMemToSubmodule] at hn
    have h1 : n * l = ((c i : ℕ) : ℤ) - ((c' i : ℕ) : ℤ) := by exact_mod_cast hn
    have h2 := (c i).2
    have h3 := (c' i).2
    have h4 := Int.eq_zero_of_abs_lt_dvd (Dvd.intro_left n h1) (abs_lt.2 ⟨by omega, by omega⟩)
    exact Fin.ext (by omega)
  have eq : {a : G | l • a = 0} = f '' Set.univ := by
    ext a
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨w, hw⟩ := gEqInl a
      choose n hn using (hb _).1 ((iffAevalIffNsmulMem k hw l).1 h)
      have p1 : ∀ i, 0 ≤ n i % l := fun i => Int.emod_nonneg _ (by omega)
      have p2 : ∀ i, n i % l < l := fun i => Int.emod_lt_of_pos _ (by omega)
      refine ⟨fun i => ⟨(n i % l).toNat, by have := p1 i; have := p2 i; omega⟩, trivial,
        ((statement_eq_proof_type k hw (hf _)).2 ((hb _).2 fun i => ⟨n i / l, ?_⟩)).symm⟩
      have h1 := hn i
      rw [map_nsmul, Finsupp.smul_apply, nsmul_eq_mul] at h1
      have h2 : (((n i % l).toNat : ℕ) : ℝ) = n i - l * ((n i / l : ℤ) : ℝ) := by
        have := (Int.toNat_of_nonneg (p1 i)).trans (Int.emod_def _ _)
        exact_mod_cast this
      rw [map_sub, Finsupp.sub_apply, hz]
      show _ = _ - (((n i % l).toNat : ℕ) : ℝ) / l
      rw [h2, h1]
      field_simp
      ring
    · rintro ⟨c, -, rfl⟩
      exact (iffAevalIffNsmulMem k (hf c) l).2 (isHomogeneousDvdCastRingHom c)
  rw [eq, inj.encard_image, Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fun, Fintype.card_fin]

theorem evalLePow (hb : ∀ z, z ∈ Λ ↔ ∀ i, ∃ n : ℤ, (n : ℝ) = b.repr z i) {S : Set E} (h : ∀ z ∈ S, z ∈ Λ ∧ ∃ w ∈ S, 2 • w = z) :
    ∀ z ∈ S, z = 0 := fun z m => b.repr.injective (Finsupp.ext fun i => by
  have all : ∀ j : ℕ, ∀ z ∈ S, ∃ n : ℤ, ((2 ^ j * n : ℤ) : ℝ) = b.repr z i := fun j => by
    induction j with
    | zero => exact fun z m => by simpa using (hb z).1 (h z m).1 i
    | succ j ih =>
      intro z m
      obtain ⟨w, hw, rfl⟩ := (h z m).2
      obtain ⟨n, hn⟩ := ih w hw
      refine ⟨n, ?_⟩
      rw [map_nsmul, Finsupp.smul_apply, ← hn, nsmul_eq_mul]
      push_cast
      ring
  obtain ⟨n, hn⟩ := (hb z).1 (h z m).1 i
  obtain ⟨n', hn'⟩ := all n.natAbs z m
  have h1 : 2 ^ n.natAbs * n' = n := Int.cast_injective (hn'.trans hn.symm)
  have h2 : |n| < 2 ^ n.natAbs := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast Nat.lt_two_pow_self
  rw [← hn, Int.eq_zero_of_abs_lt_dvd (Dvd.intro _ h1) h2]
  simp)

theorem both {g : ℕ} {Λ : AddSubgroup (Fin g → ℂ)} {u : AddSubgroup ((Fin g → ℂ) × G)} (d : DiscreteTopology Λ)
    (s : span ℝ (Λ : Set (Fin g → ℂ)) = ⊤) (gEqInl : ∀ a, ∃ z, (z, a) ∈ u)
    (k : (∀ z, (z, 0) ∈ u ↔ z ∈ Λ) ∧ ∀ a, (0, a) ∈ u → a = 0) (tor : ∀ z (n : ℕ), n ≠ 0 → n • z ∈ Λ → ∃ a, (z, a) ∈ u) :
    (∀ l : ℕ, l ≠ 0 → {a : G | l • a = 0}.encard = (l ^ (2 * g) : ℕ)) ∧
      ∀ (K : AddSubgroup G) (U : Submodule ℂ (Fin g → ℂ)) (N : ℕ), N ≠ 0 → (∀ z ∈ U, z ∈ span ℝ (U ∩ Λ : Set _)) →
        (∀ z a, (z, a) ∈ u → (z ∈ U → a ∈ K) ∧ (a ∈ K → ∃ l ∈ Λ, N • z - l ∈ U)) → (∀ a ∈ K, 2 • a = 0 → a = 0) →
          (K : Set G).Finite := by
  obtain ⟨b, hb⟩ := linearIndependentMemSubmodule Λ d s
  have rk : finrank ℝ (Fin g → ℂ) = 2 * g := by
    simp [Module.finrank_pi_fintype, Complex.finrank_real_complex, mul_comm]
  have c : ∀ l : ℕ, l ≠ 0 → {a : G | l • a = 0}.encard = (l ^ (2 * g) : ℕ) := fun l analyticAtInProof => by
    rw [logLeFinrank b hb gEqInl k tor analyticAtInProof, Fintype.card_fin, rk]
  refine ⟨c, fun K U N inlInr_2 hU h two => (Set.finite_of_encard_eq_coe (c N inlInr_2)).subset fun a m => ?_⟩
  have z0 := evalLePow b hb (S := (U ∩ Λ : Set _)) fun z m => ⟨m.2, by
    have e : 2 • ((2 : ℂ)⁻¹ • z) = z := by
      rw [two_smul, ← add_smul]
      norm_num
    have hByIdentity_641 : 2 • ((2 : ℂ)⁻¹ • z) ∈ Λ := by
      rw [e]
      exact m.2
    have hSmulMemIdentity_2 := U.smul_mem (2 : ℂ)⁻¹ m.1
    obtain ⟨a, ha⟩ := tor _ 2 two_ne_zero hByIdentity_641
    exact ⟨_, ⟨hSmulMemIdentity_2, (aevalIff k ha).1 (two a ((h _ a ha).1 hSmulMemIdentity_2) ((iffAevalIffNsmulMem k ha 2).2 hByIdentity_641))⟩, e⟩⟩
  obtain ⟨z, hz⟩ := gEqInl a
  obtain ⟨l, hZLattice, hl⟩ := (h z a hz).2 m
  have := hU _ hl
  rw [span_eq_bot.2 z0, mem_bot, sub_eq_zero] at this
  exact (iffAevalIffNsmulMem k hz N).2 (this ▸ hZLattice)

end CanonicalHeights.P.submoduleInProof_4
