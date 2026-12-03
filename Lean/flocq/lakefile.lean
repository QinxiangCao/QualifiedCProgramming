import Lake

open Lake DSL

package «flocq» where

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "v4.25.2"

@[default_target]
lean_lib Coq where

@[default_target]
lean_lib Flocq where

@[default_target]
lean_lib FlocqTests where
  roots := #[`FlocqTests]

@[default_target]
lean_lib FlocqFoundationTests where
  roots := #[`FlocqFoundationTests]

@[default_target]
lean_lib FlocqFoundationApiTests where
  roots := #[`FlocqFoundationApiTests]

@[default_target]
lean_lib FlocqRoundingFoundationTests where
  roots := #[`FlocqRoundingFoundationTests]

@[default_target]
lean_lib FlocqNormalizationTests where
  roots := #[`FlocqNormalizationTests]

@[default_target]
lean_lib FlocqNormalizationContractTests where
  roots := #[`FlocqNormalizationContractTests]

@[default_target]
lean_lib FlocqPayloadTests where
  roots := #[`FlocqPayloadTests]

@[default_target]
lean_lib FlocqBitsSourceTests where
  roots := #[`FlocqBitsSourceTests]
