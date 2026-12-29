.PHONY: verify preflight
export path

verify preflight:
	@test -n "$$path" || { echo "Usage: make $@ path=FILE.thy [TV_FLAGS=...]"; exit 1; }
	python3 -B experiments/tv/verify.py "$$path" $(if $(filter preflight,$@),--preflight) $(TV_FLAGS)
