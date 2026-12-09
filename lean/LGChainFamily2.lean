import Mathlib
import LGChainFamily

namespace DM3LG
open Finset

variable {m : ℕ} {Ω : Type*}

namespace StrFam
variable {R : RankOne m} {X : Finset Ω} {F E : Ω → Ω} {a : Ω → ℕ → ℤ} {n : ℕ} {wt : Ω → Lat m}
  (H : StrFam R X F E a n wt)
include H

open Classical in
/-- the tops: the elements with trivial raising -/
noncomputable def tops (X : Finset Ω) (a : Ω → ℕ → ℤ) (n : ℕ) : Finset Ω := X.filter (fun x => minH (a x) n = 0)

/-- **string decomposition of a sum** -/
theorem sum_strings {M : Type*} [AddCommMonoid M] (g : Ω → M) :
    ∑ p ∈ X, g p = ∑ x ∈ tops X a n, ∑ k ∈ range ((uh (a x) n).toNat + 1), g (F^[k] x) := by
  classical
  rw [Finset.sum_sigma']
  symm
  refine Finset.sum_bij' (fun z _ => F^[z.2] z.1)
    (fun p _ => (⟨E^[(-minH (a p) n).toNat] p, (-minH (a p) n).toNat⟩ : Σ _ : Ω, ℕ)) ?_ ?_ ?_ ?_ ?_
  · intro z hz
    simp only [tops, Finset.mem_sigma, Finset.mem_filter, Finset.mem_range] at hz
    obtain ⟨⟨hx, h0⟩, hk⟩ := hz
    have hm := minH_le (a z.1) n (le_refl n)
    exact (H.iterF hx h0 z.2 (by omega)).1
  · intro p hp
    simp only [tops, Finset.mem_sigma, Finset.mem_filter, Finset.mem_range]
    have hd : (((-minH (a p) n).toNat : ℕ) : ℤ) = -minH (a p) n :=
      Int.toNat_of_nonneg (by have := minH_nonpos (a p) n; omega)
    obtain ⟨hx, he⟩ := H.iterE hp (-minH (a p) n).toNat (by omega)
    have hu := H.unit p hp
    have hd2 := eI_data hu (-minH (a p) n).toNat (by omega)
    have htop := top_of hu
    refine ⟨⟨hx, ?_⟩, ?_⟩
    · rw [he]; exact htop.2
    · rw [he]
      have hm := minH_le (a p) n (le_refl n)
      have := hd2.2.2
      omega
  · intro z hz
    simp only [tops, Finset.mem_sigma, Finset.mem_filter, Finset.mem_range] at hz
    obtain ⟨⟨hx, h0⟩, hk⟩ := hz
    have hm := minH_le (a z.1) n (le_refl n)
    obtain ⟨h1, h2, h3⟩ := H.iterF hx h0 z.2 (by omega)
    have hmin : minH (a (F^[z.2] z.1)) n = -(z.2 : ℤ) := by
      rw [h2]; exact (fI_data (H.unit z.1 hx) h0 z.2 (by omega)).2.1
    have hk0 : (-minH (a (F^[z.2] z.1)) n).toNat = z.2 := by rw [hmin]; simp
    apply Sigma.ext
    · simp only []
      rw [hk0]; exact H.EF_iter hx h0 z.2 (by omega)
    · simp only []; rw [hk0]
  · intro p hp
    have hd : (((-minH (a p) n).toNat : ℕ) : ℤ) = -minH (a p) n :=
      Int.toNat_of_nonneg (by have := minH_nonpos (a p) n; omega)
    exact H.FE_iter hp (-minH (a p) n).toNat (by omega)
  · intro z hz; rfl

end StrFam
end DM3LG
