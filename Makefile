.PHONY: verify preflight translations
export path

verify preflight translations:
	@test -n "$$path" || { echo "Usage: make $@ path=FILE.thy [TV_FLAGS=...]"; exit 1; }
	python3 -B tools/tv/verify.py "$$path" $(if $(filter preflight,$@),--preflight) $(if $(filter translations,$@),--translations-only) $(TV_FLAGS)

# These targets build the repository itself. TV commands above keep their
# original toolchain selection and operate on one input theory.
ISABELLE ?= isabelle
I2R_BACKEND ?= ../Isabelle2Rust

.PHONY: check check-isabelle check-rust
check: check-isabelle check-rust

check-isabelle:
	"$(ISABELLE)" build -b $(ISABELLE_BUILD_OPTIONS) -o quick_and_dirty=false -d "$(I2R_BACKEND)" -D theories

check-rust:
	shasum -a 256 -c SHA256SUMS
	cd unoptimized && shasum -a 256 -c SHA256SUMS
	cmp src/ast.rs unoptimized/src/ast.rs
	cargo +1.94.0 test --locked
	python3 -B tools/frontend/check_driver.py
