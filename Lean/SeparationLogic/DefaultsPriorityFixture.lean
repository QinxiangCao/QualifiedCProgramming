import Init

-- Imported before the source-compatible generic sum instance in the API test.
namespace DefaultsPriorityFixture
inductive Payload where
  | value
  deriving Inhabited
instance concreteSum : Inhabited (Sum Payload Bool) := ⟨Sum.inr true⟩
end DefaultsPriorityFixture
