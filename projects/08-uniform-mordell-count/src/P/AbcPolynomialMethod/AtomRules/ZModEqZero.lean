import P.AbcPolynomialMethod.AtomRules.ArithmeticCondition

noncomputable section
namespace Arithmetic.E.AtomRulesTheory
open ArithmeticProofFramework
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 UltrafilterTendstoAtTopRepData)

section CMFieldPropertiesImpl
variable {α β : Type}

theorem arithmeticEq_9 (g : α → β) (x y : submoduleInProof_6 α) : (x ⊓ y).map g = x.map g ⊓ y.map g := rfl

theorem arithmeticEq_6 (g : α → β) (x y : submoduleInProof_6 α) : (x ⊔ y).map g = x.map g ⊔ y.map g := rfl

theorem submoduleIdentity_99 (g : α → β) (a : α) : (submoduleInProof_6.atom a).map g = submoduleInProof_6.atom (g a) := rfl

theorem submoduleIdentity_71 (g : α → β) (x₀ : submoduleInProof_6 α) (l : List (submoduleInProof_6 α)) :
    (submoduleInProof_6.submoduleInProof_118 x₀ l).map g = submoduleInProof_6.submoduleInProof_118 (x₀.map g) (l.map (submoduleInProof_6.map g)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (submoduleInProof_6.inf (y.map g)) ih

theorem submoduleIdentity_66 (g : α → β) (x₀ : submoduleInProof_6 α) (l : List (submoduleInProof_6 α)) :
    (submoduleInProof_6.submoduleInProof_45 x₀ l).map g = submoduleInProof_6.submoduleInProof_45 (x₀.map g) (l.map (submoduleInProof_6.map g)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (submoduleInProof_6.sup (y.map g)) ih

theorem accCardIdentity_4 {γ : Type} (g : α → submoduleInProof_6 β) (h : β → γ) (x : submoduleInProof_6 α) :
    (x.accCard g).map h = x.accCard fun a => (g a).map h :=
  submoduleInProof_6.accCardIdentity _ _ _
end CMFieldPropertiesImpl

section UltrafilterTendstoAtTopRepData
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (s : UltrafilterTendstoAtTopRepData) {V V' : Type} [Zero V] [Zero V']
  (f : V → V') (hf : f 0 = 0)
include hf

theorem depIdentity_52 (a : G.DepTightData dep V) (ha : a.y = 0) :
    a.map f = (⟨0, a.s, a.t, a.β⟩ : G.DepTightData dep V') := by
  unfold G.DepTightData.map
  rw [ha, hf]

theorem depInProof_65 : (G.UltrafilterTendstoAtTopRepData.M dep s (V := V)).map (G.DepTightData.map f) = G.UltrafilterTendstoAtTopRepData.M dep s (V := V') := by
  have hDepIdentity_5 : ∀ b, (G.UltrafilterTendstoAtTopRepData.depInProof_7 dep s b : submoduleInProof_6 (G.DepTightData dep V)).map (G.DepTightData.map f) = G.UltrafilterTendstoAtTopRepData.depInProof_7 dep s b := fun b =>
    congrArg₂ submoduleInProof_6.inf (congrArg submoduleInProof_6.atom (depIdentity_52 f hf _ rfl))
      (congrArg submoduleInProof_6.atom (depIdentity_52 f hf _ rfl))
  unfold G.UltrafilterTendstoAtTopRepData.M
  generalize (Finset.univ : Finset (G.FamElimInrDepNilData dep)).toList = L
  cases L with
  | nil => exact congrArg submoduleInProof_6.atom (depIdentity_52 f hf _ rfl)
  | cons b l =>
    rw [submoduleIdentity_71, hDepIdentity_5, List.map_map, show (submoduleInProof_6.map (G.DepTightData.map f) ∘ G.UltrafilterTendstoAtTopRepData.depInProof_7 dep s) = G.UltrafilterTendstoAtTopRepData.depInProof_7 dep s from
      funext hDepIdentity_5]

theorem depInProof_73 : (G.UltrafilterTendstoAtTopRepData.idealMvPowerSeries dep s (V := V)).map (G.DepTightData.map f) = G.UltrafilterTendstoAtTopRepData.idealMvPowerSeries dep s (V := V') := by
  unfold G.UltrafilterTendstoAtTopRepData.idealMvPowerSeries
  rw [arithmeticEq_9, depInProof_65 s f hf, submoduleIdentity_66, List.map_map, submoduleIdentity_99, depIdentity_52 f hf _ rfl]
  congr 2
  refine List.map_congr_left fun b _ => ?_
  exact congrArg submoduleInProof_6.atom (depIdentity_52 f hf _ rfl)

theorem depIdentity_43 {W : Type} (g : W → V) (a : Arithmetic.IhCases ι W) :
    (G.UltrafilterTendstoAtTopRepData.S dep s (G.pointInProof g a)).map (G.DepTightData.map f) = G.UltrafilterTendstoAtTopRepData.S dep s (G.pointInProof (f ∘ g) a) := by
  cases a with
  | t z U θ =>
    simp only [G.pointInProof, G.UltrafilterTendstoAtTopRepData.S]
    rw [arithmeticEq_6, arithmeticEq_9, depInProof_65 s f hf, depInProof_73 s f hf, submoduleIdentity_99]
    rfl
  | c ω γ =>
    simp only [G.pointInProof, G.UltrafilterTendstoAtTopRepData.S]
    rw [arithmeticEq_6, arithmeticEq_9, depInProof_65 s f hf, depInProof_73 s f hf, submoduleIdentity_99, depIdentity_52 f hf _ rfl]
    rfl
end UltrafilterTendstoAtTopRepData

theorem zModUnfold : ArithmeticPrimeCondition_2 := by
  intro T s p _ _ W ζ σ E y' h0 b x
  have hf : (fun v : Pt T => fun l => ((y' v.1 l : ℤ) : ZMod (p ^ T.n))) 0 = 0 := funext h0
  unfold G.subInProof_4 up
  rw [accCardIdentity_4]
  refine congrArg (submoduleInProof_6.eval _) (congrArg (fun F => submoduleInProof_6.accCard F x) (funext fun a => ?_))
  exact (depIdentity_43 s (fun v : Pt T => fun l => ((y' v.1 l : ℤ) : ZMod (p ^ T.n))) hf
    (fun v => ((v, b) : Pt T)) a).symm

theorem zModEqZero_2 : ArithmeticZModCondition := by
  intro T Q J q y e p y' hOverEqArithmetic hV hR l
  have hy : y T.o l = 0 := by rw [hV.zero]; rfl
  have he : e T.o l = 0 := by rw [hV.small T.o hOverEqArithmetic.zero]; rfl
  have h := hR T.o l
  rw [hy, he, pow_zero, one_mul] at h
  have h' : ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = ((0 : ℤ) : ZMod (p ^ T.n)) :=
    (ZMod.intCast_eq_intCast_iff _ _ _).2 (by rw [Nat.cast_pow]; exact h)
  rw [h', Int.cast_zero]

end Arithmetic.E.AtomRulesTheory
