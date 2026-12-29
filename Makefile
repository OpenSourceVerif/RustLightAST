.PHONY: verify preflight translations
export path

verify preflight translations:
	@test -n "$$path" || { echo "Usage: make $@ path=FILE.thy [TV_FLAGS=...]"; exit 1; }
	python3 -B experiments/tv/verify.py "$$path" $(if $(filter preflight,$@),--preflight) $(if $(filter translations,$@),--translations-only) $(TV_FLAGS)
